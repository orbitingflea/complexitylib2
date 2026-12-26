/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Regions
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Recursive `AddressSpaceStore` Layouts, Invariants, and Framing for Subconstant-Redundancy Trees

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.2 and 5.6). Decomposes the canonical `27`-region `AddressSpaceStore CoreRegion` of
`Layout.Regions` into recursive per-subtree and per-root `BitLayout`s, defines the recursive
`TreeStoreRep` invariant, proves the `RootSubtreeRep.focus` zipper decomposition, and establishes
store-level framing across single-node and level-1 root-forest writes. Equivalence with flat
`Layout.TreeMemRep` and component-wise transfers live in `SubtreeSpace`.

Each node at level `2 ≤ ℓ ≤ P.depth` is indexed by `NodeSlot`, separating its primary (or
alternate) hash seed, authoritative node metadata (`sub3` for `3 ≤ ℓ ≤ P.depth`, `innerMeta` for
`ℓ = 2 < P.depth`, or `leafSub2` for `ℓ = P.depth = 2`), mirrored level-3 DFS hash seed (`sub3Seed`
for `3 ≤ ℓ ≤ P.depth`), waiting list, leaf spillover
header, and payload. Every layout is parameterized by `seedPort ∈ {.seeds, .altSeeds}` so primary
and alternate seed banks share one disjointness proof.

## Main definitions

* `NodeSlot`, `SubtreeSlot`, `SubtreeSlot.resolve`, `RootSlot`, `RootSubtreeSlot`, `AncSpineSlot`,
  `OffSpineSlot`: per-node, recursive subtree, level-1 root, strict ancestor-spine, and off-spine
  sibling-subtree slot indices, plus recursive coordinate resolution.
* `topSeedSpan`, `rootPoolValSpan`, `nodeSpanWith`, `rootSpanWith`: canonical `BitSpan CoreRegion`
  placements for the level-0 seed, shared root-pool value array, and node and level-1 root slots.
* `nonRepStreamRegions`: `CoreRegion`s outside `TreeStoreRep`'s framed bitstream state (`scratch`,
  `clmul`, `altSeeds`, workspace `tmpHdr` through `rKeys`, and `guard`; `clmul` is preserved
  separately by callers' `ClmulTabRep` premise).
* `subtreeLayoutWith`, `rootSubtreeLayoutWith`, `ancSpineLayoutWith`, `offSpineLayoutWith`:
  pairwise-disjoint `BitLayout`s over `CoreRegion` parameterized by `seedPort`.
* `InnerNodeRep`, `LeafNodeRep`, `RootNodeRep`, `SubtreeRep`, `RootSubtreeRep`, `AncSpineRep`,
  `OffSpineRep`, `StaticTabsRep`, `SharedRootPoolRep`, `TreeStoreRep`: recursive
  `AddressSpaceStore` representation invariants parameterized by active root count `tc` and
  abstract root-pool value row `row`.

## Main results

* `rootPoolVal_add_eq`, `rootOff_shift`: `payloadBaseOffOf` endpoint of `rootPoolValSpan` and
  translation of canonical root-forest section offsets from `forestBitOff = 0`.
* `nodeSpanWith_fit`, `rootSpanWith_fit`, `nodeSpan_inner_nodeMeta_eq`,
  `nodeSpan_leaf_nodeMeta_eq`, `offSpine_disj_subtree`: region containment for every node and
  level-1 root slot, canonical `metaBitOff` and `leafSubBitOff` alignment of inner and leaf
  `nodeMeta` slots, and disjointness of `offSpineLayoutWith` from any footprint lifted along
  `subtreeLayoutWith`.
* `SubtreeRep.congr_state`, `SubtreeRep.iff_forall_inSubtree`: subtree-local `TreeState` congruence
  and flat `InSubtree` characterization of `SubtreeRep`.
* `RootSubtreeRep.focus`: zipper equivalence decomposing `RootSubtreeRep` at the level-1 ancestor
  of `(l₀, u₀)` into `SubtreeRep`, `AncSpineRep`, and `OffSpineRep`.
* `TreeStoreRep.of_node_write`, `TreeStoreRep.of_rootForest_write`: store-level framing across
  single-node slot mutations and level-1 root-forest mutations.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace

open Cslib.WordRAM
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.Tactic
open scoped BigOperators

/-! ## Section 1: Slot Indices, Canonical Spans, and Disjoint `BitLayout`s -/

/-- Logical bit-slice slots owned by one internal or leaf node at level `2 ≤ ℓ ≤ depth`. -/
inductive NodeSlot where
  /-- Primary or alternate per-node hash seed (`seedPort`). -/
  | seed
  /-- Inner SWAR metadata (`ℓ < depth`) or leaf subset index (`ℓ = depth`). -/
  | nodeMeta
  /-- Mirrored hash seed inside `CoreRegion.sub3` for `3 ≤ ℓ ≤ depth` (empty for `ℓ < 3`). -/
  | sub3Seed
  /-- Per-node waiting-list slice in `CoreRegion.wait`. -/
  | wait
  /-- Leaf spillover-vector header in `CoreRegion.leafSpill` (empty for `ℓ < depth`). -/
  | spillHdr
  /-- Inner `(quot, val)` payload slots or leaf spillover slots in `CoreRegion.valStore`. -/
  | payload
  deriving DecidableEq, Repr

/-- Recursive slot index addressing every `NodeSlot` inside a subtree rooted at level `l`. -/
inductive SubtreeSlot (P : TreeSchedule) : ℕ → Type where
  /-- Slot belonging directly to the subtree root at level `l`. -/
  | here {l : ℕ} (f : NodeSlot) : SubtreeSlot P l
  /-- Slot inside child branch `b` at level `l + 1`. -/
  | child {l : ℕ} (h : l < P.depth) (b : Fin (2 ^ P.branchBits l))
      (s : SubtreeSlot P (l + 1)) : SubtreeSlot P l

/-- Logical bit-slice slots owned by one level-1 root node. -/
inductive RootSlot where
  /-- Primary or alternate level-1 hash seed (`seedPort`). -/
  | seed
  /-- Active count and lazy insertion-count header pair (`2 * ptrBits`). -/
  | hdr
  /-- SWAR B+-tree slice. -/
  | btree
  /-- Dense local key array. -/
  | keys
  /-- Dense local quotient array. -/
  | quots
  deriving DecidableEq, Repr

/-- Slot index addressing a level-1 root node together with all of its level-2 child subtrees. -/
inductive RootSubtreeSlot (P : TreeSchedule) : Type where
  /-- Slot of the level-1 root node itself. -/
  | root (f : RootSlot)
  /-- Slot inside level-2 child branch `b`. -/
  | child (b : Fin (2 ^ P.branchBits 1)) (s : SubtreeSlot P 2)

/-- Slot index for the strict ancestors of a level-`l₀` node (level-1 root plus `2 ≤ j < l₀`). -/
inductive AncSpineSlot (l₀ : ℕ) : Type where
  /-- Slot of the level-1 root ancestor. -/
  | root (f : RootSlot)
  /-- Slot of the strict inner ancestor at level `j`. -/
  | inner (j : ℕ) (h2 : 2 ≤ j) (hlt : j < l₀) (f : NodeSlot)

/-- Slot index for every sibling subtree branching off the ancestor spine from level `1` to
`(l₀, u₀)`. -/
structure OffSpineSlot (P : TreeSchedule) (l₀ : ℕ) (u₀ : Fin (P.numNodes l₀)) where
  /-- Parent level along the spine (`1 ≤ lvl < l₀`). -/
  lvl : ℕ
  /-- Parent level is at least `1`. -/
  h1 : 1 ≤ lvl
  /-- Parent level is strictly above `l₀`. -/
  hlt : lvl < l₀
  /-- Sibling child branch diverging from `u₀`'s spine. -/
  branch : Fin (2 ^ P.branchBits lvl)
  /-- The chosen branch differs from `u₀`'s ancestor branch at level `lvl`. -/
  hne : branch ≠ P.childBranch lvl (P.ancestorAt hlt u₀)
  /-- Recursive slot inside the sibling subtree at level `lvl + 1`. -/
  slot : SubtreeSlot P (lvl + 1)

/-- Resolve a recursive `SubtreeSlot` rooted at `(l, u)` to its global `(level, nodeIdx, slot)`. -/
@[expose] def SubtreeSlot.resolve {P : TreeSchedule} :
    ∀ {l : ℕ}, Fin (P.numNodes l) → SubtreeSlot P l → ℕ × ℕ × NodeSlot
  | l, u, .here f => (l, u.val, f)
  | l, u, .child _ b s => s.resolve (P.childNodeEquiv l (u, b))

/-- Span of the level-0 top-router hash seed inside `CoreRegion.seeds`. -/
@[expose] def topSeedSpan (P : TreeSchedule) : BitSpan CoreRegion :=
  ⟨.seeds, 0, P.nodeHashSeedBits 0⟩

/-- `CoreRegion`s outside `TreeStoreRep`'s framed bitstream invariants (`scratch`, `clmul`,
`altSeeds`, workspace `tmpHdr` through `rKeys`, and `guard`); `clmul` is re-supplied via an
explicit `ClmulTabRep` premise on the framing theorems. -/
@[expose] def nonRepStreamRegions : Set CoreRegion :=
  Set.ofPred fun rg =>
    rg.toFin.val < 2 ∨ rg = .altSeeds ∨ (11 ≤ rg.toFin.val ∧ rg.toFin.val < 23) ∨
      rg.toFin.val = 26

section Spans

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Span of the shared level-1 root-pool value array at the front of `CoreRegion.valStore`. -/
@[expose] def rootPoolValSpan (h : ValidRegime U V n R p_min q_min p_max q_max) :
    BitSpan CoreRegion :=
  let P := canonicalSchedule h
  ⟨.valStore, 0, P.rootValPoolCap * Nat.clog 2 P.valBound⟩

/-- Canonical `BitSpan CoreRegion` of slot `f` at node `(ℓ, u)` (`2 ≤ ℓ ≤ depth`), placing `.seed`
on `seedPort`. -/
@[expose] def nodeSpanWith (h : ValidRegime U V n R p_min q_min p_max q_max)
    (seedPort : CoreRegion) (ℓ u : ℕ) (f : NodeSlot) : BitSpan CoreRegion :=
  let P := canonicalSchedule h
  let vb := Nat.clog 2 P.valBound
  let pv := P.rootValPoolCap * vb
  let cb := cumBranchFrom P 3 ℓ
  let s3Off := sub3RelNodeOff P (u / 2 ^ cb) ℓ (u % 2 ^ cb)
  match f with
  | .seed => ⟨seedPort, (∑ j ∈ Finset.range ℓ, levelSeedSliceBits P j) +
      u * P.nodeHashSeedBits ℓ, P.nodeHashSeedBits ℓ⟩
  | .nodeMeta =>
    if 3 ≤ ℓ then
      ⟨.sub3, s3Off + P.nodeHashSeedBits ℓ,
        if ℓ < P.depth then nodeInnerMetaBits P ℓ else leafSubBitsOf P⟩
    else if ℓ < P.depth then
      ⟨.innerMeta, (∑ j ∈ Finset.range ℓ, levelInnerMetaSliceBits P j) +
        u * nodeInnerMetaBits P ℓ, nodeInnerMetaBits P ℓ⟩
    else
      ⟨.leafSub2, u * leafSubBitsOf P, leafSubBitsOf P⟩
  | .sub3Seed =>
    if 3 ≤ ℓ then ⟨.sub3, s3Off, P.nodeHashSeedBits ℓ⟩ else ⟨.sub3, 0, 0⟩
  | .wait => ⟨.wait, (∑ j ∈ Finset.range ℓ, levelWaitSliceBits P j) +
      u * nodeWaitSliceBits P ℓ, nodeWaitSliceBits P ℓ⟩
  | .spillHdr =>
    if ℓ < P.depth then ⟨.leafSpill, 0, 0⟩
    else ⟨.leafSpill, u * leafSpillHdrBitsOf P, leafSpillHdrBitsOf P⟩
  | .payload =>
    if ℓ < P.depth then
      let s := P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + vb)
      ⟨.valStore, pv + cumPayloadQuotBitsOf P ℓ + cumPayloadSlotsOf P ℓ * vb + u * s, s⟩
    else
      let s := leafN P * Spillover.memBits (leafX P) (leafN P)
      ⟨.valStore, pv + cumPayloadQuotBitsOf P P.depth +
        cumPayloadSlotsOf P P.depth * vb + u * s, s⟩

/-- Canonical `BitSpan CoreRegion` of slot `f` at level-1 root `u₁`, placing `.seed` on
`seedPort`. -/
@[expose] def rootSpanWith (h : ValidRegime U V n R p_min q_min p_max q_max)
    (seedPort : CoreRegion) (u₁ : ℕ) (f : RootSlot) : BitSpan CoreRegion :=
  let P := canonicalSchedule h
  let fe0 := canonicalRootForestEnv h 0 0 0
  match f with
  | .seed => ⟨seedPort, (∑ j ∈ Finset.range 1, levelSeedSliceBits P j) +
      u₁ * P.nodeHashSeedBits 1, P.nodeHashSeedBits 1⟩
  | .hdr => ⟨.rootMeta, u₁ * (2 * fe0.ptrBits), 2 * fe0.ptrBits⟩
  | .btree => ⟨.rootMeta, rootSlicesOff fe0 + u₁ * oneSliceBits fe0, oneSliceBits fe0⟩
  | .keys => ⟨.rootMeta, rootKeyArrOff fe0 + u₁ * (fe0.tableCap1 * fe0.fpBits),
      fe0.tableCap1 * fe0.fpBits⟩
  | .quots => ⟨.rootMeta, rootQuotArrOff fe0 + u₁ * (fe0.tableCap1 * fe0.quot1Bits),
      fe0.tableCap1 * fe0.quot1Bits⟩

private theorem ico_disj_of_sep {a₁ l₁ a₂ l₂ : ℕ}
    (h : l₁ = 0 ∨ l₂ = 0 ∨ a₁ + l₁ ≤ a₂ ∨ a₂ + l₂ ≤ a₁) :
    Disjoint (Set.Ico a₁ (a₁ + l₁)) (Set.Ico a₂ (a₂ + l₂)) :=
  Set.Ico_disjoint_Ico.mpr (by omega)

private theorem stride_disj {b u₁ u₂ s : ℕ} (hne : u₁ ≠ u₂) :
    Disjoint (Set.Ico (b + u₁ * s) (b + u₁ * s + s))
      (Set.Ico (b + u₂ * s) (b + u₂ * s + s)) := by
  have ht := StrideOmega.mul_trichotomy u₁ u₂ s
  exact ico_disj_of_sep (by omega)

private theorem cum_slot_disj (f : ℕ → ℕ) {ℓ₁ ℓ₂ u₁ u₂ c₁ c₂ s₁ s₂ : ℕ}
    (hu₁ : u₁ < c₁) (hu₂ : u₂ < c₂) (hf₁ : f ℓ₁ = c₁ * s₁) (hf₂ : f ℓ₂ = c₂ * s₂)
    (hseq : ℓ₁ = ℓ₂ → s₁ = s₂) (hne : ℓ₁ ≠ ℓ₂ ∨ u₁ ≠ u₂) :
    Disjoint
      (Set.Ico ((∑ j ∈ Finset.range ℓ₁, f j) + u₁ * s₁)
        ((∑ j ∈ Finset.range ℓ₁, f j) + u₁ * s₁ + s₁))
      (Set.Ico ((∑ j ∈ Finset.range ℓ₂, f j) + u₂ * s₂)
        ((∑ j ∈ Finset.range ℓ₂, f j) + u₂ * s₂ + s₂)) := by
  rcases Nat.lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
  · have he := level_slot_end_le f (b := 0) hlt hu₁ hf₁
    exact ico_disj_of_sep (by omega)
  · obtain rfl := hseq rfl
    exact stride_disj (hne.resolve_left fun hc => hc rfl)
  · have he := level_slot_end_le f (b := 0) hgt hu₂ hf₂
    exact ico_disj_of_sep (by omega)

private theorem seed_slot_disj (P : TreeSchedule) {ℓ₁ ℓ₂ u₁ u₂ : ℕ}
    (h₁ : ℓ₁ ≤ P.depth) (h₂ : ℓ₂ ≤ P.depth)
    (hu₁ : u₁ < P.numNodes ℓ₁) (hu₂ : u₂ < P.numNodes ℓ₂) (hne : ℓ₁ ≠ ℓ₂ ∨ u₁ ≠ u₂) :
    Disjoint
      (Set.Ico ((∑ j ∈ Finset.range ℓ₁, levelSeedSliceBits P j) + u₁ * P.nodeHashSeedBits ℓ₁)
        ((∑ j ∈ Finset.range ℓ₁, levelSeedSliceBits P j) + u₁ * P.nodeHashSeedBits ℓ₁ +
          P.nodeHashSeedBits ℓ₁))
      (Set.Ico ((∑ j ∈ Finset.range ℓ₂, levelSeedSliceBits P j) + u₂ * P.nodeHashSeedBits ℓ₂)
        ((∑ j ∈ Finset.range ℓ₂, levelSeedSliceBits P j) + u₂ * P.nodeHashSeedBits ℓ₂ +
          P.nodeHashSeedBits ℓ₂)) :=
  cum_slot_disj (levelSeedSliceBits P) hu₁ hu₂
    (levelSeedSliceBits_eq P h₁) (levelSeedSliceBits_eq P h₂) (fun he => he ▸ rfl) hne

private theorem sub3RelOff_end_le (P : TreeSchedule) {j k v : ℕ}
    (h3j : 3 ≤ j) (hjk : j < k) (hv : v < 2 ^ cumBranchFrom P 3 j) :
    sub3RelOff P (leafSubBitsOf P) j + v * sub3NodeBits P (leafSubBitsOf P) j +
      sub3NodeBits P (leafSubBitsOf P) j ≤ sub3RelOff P (leafSubBitsOf P) k := by
  have hsum : sub3RelOff P (leafSubBitsOf P) j +
      (P.numNodes j / P.numNodes 3) * sub3NodeBits P (leafSubBitsOf P) j ≤
      sub3RelOff P (leafSubBitsOf P) k := by
    dsimp only [sub3RelOff]
    rw [← Finset.sum_Ico_succ_top h3j
      (fun m => (P.numNodes m / P.numNodes 3) * sub3NodeBits P (leafSubBitsOf P) m)]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hjk)
  rw [numNodes_div_eq_two_pow_cumBranchFrom P h3j] at hsum
  have hm := StrideOmega.mul_add_le_of_lt (s := sub3NodeBits P (leafSubBitsOf P) j) hv
  omega

private theorem sub3RelNodeOff_sep (P : TreeSchedule) {ℓ₁ ℓ₂ u₁ u₂ : ℕ}
    (h3₁ : 3 ≤ ℓ₁) (hd₁ : ℓ₁ ≤ P.depth) (h3₂ : 3 ≤ ℓ₂) (hd₂ : ℓ₂ ≤ P.depth)
    (hne : ℓ₁ ≠ ℓ₂ ∨ u₁ ≠ u₂) :
    let o (ℓ u : ℕ) :=
      sub3RelNodeOff P (u / 2 ^ cumBranchFrom P 3 ℓ) ℓ (u % 2 ^ cumBranchFrom P 3 ℓ)
    o ℓ₁ u₁ + sub3NodeBits P (leafSubBitsOf P) ℓ₁ ≤ o ℓ₂ u₂ ∨
      o ℓ₂ u₂ + sub3NodeBits P (leafSubBitsOf P) ℓ₂ ≤ o ℓ₁ u₁ := by
  have hm₁ := Nat.mod_lt u₁ (Nat.two_pow_pos (cumBranchFrom P 3 ℓ₁))
  have hm₂ := Nat.mod_lt u₂ (Nat.two_pow_pos (cumBranchFrom P 3 ℓ₂))
  dsimp only [sub3RelNodeOff]
  by_cases hq : u₁ / 2 ^ cumBranchFrom P 3 ℓ₁ = u₂ / 2 ^ cumBranchFrom P 3 ℓ₂
  · rw [hq]
    rcases Nat.lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
    · have he := sub3RelOff_end_le P h3₁ hlt hm₁
      omega
    · have hrem : u₁ % 2 ^ cumBranchFrom P 3 ℓ₁ ≠ u₂ % 2 ^ cumBranchFrom P 3 ℓ₁ := fun hr =>
        (hne.resolve_left fun hc => hc rfl) (by
          rw [← Nat.div_add_mod u₁ (2 ^ cumBranchFrom P 3 ℓ₁),
            ← Nat.div_add_mod u₂ (2 ^ cumBranchFrom P 3 ℓ₁), hq, hr])
      have ht := StrideOmega.mul_trichotomy (u₁ % 2 ^ cumBranchFrom P 3 ℓ₁)
        (u₂ % 2 ^ cumBranchFrom P 3 ℓ₁) (sub3NodeBits P (leafSubBitsOf P) ℓ₁)
      omega
    · have he := sub3RelOff_end_le P h3₂ hgt hm₂
      omega
  · have hr₁ := sub3RelOff_add_node_le_total P (leafSubBitsOf P) h3₁ hd₁ hm₁
    have hr₂ := sub3RelOff_add_node_le_total P (leafSubBitsOf P) h3₂ hd₂ hm₂
    have ht := StrideOmega.mul_trichotomy (u₁ / 2 ^ cumBranchFrom P 3 ℓ₁)
      (u₂ / 2 ^ cumBranchFrom P 3 ℓ₂) (sub3TotalBits P (leafSubBitsOf P))
    omega

private theorem sub3_slot_spec (h : ValidRegime U V n R p_min q_min p_max q_max)
    {sp : CoreRegion} (hsp : sp = .seeds ∨ sp = .altSeeds)
    {ℓ u : ℕ} {f : NodeSlot}
    (hp : (nodeSpanWith h sp ℓ u f).port = .sub3) :
    let P := canonicalSchedule h
    let p := nodeSpanWith h sp ℓ u f
    let o := sub3RelNodeOff P (u / 2 ^ cumBranchFrom P 3 ℓ) ℓ (u % 2 ^ cumBranchFrom P 3 ℓ)
    (p.off = 0 ∧ p.len = 0) ∨
      (3 ≤ ℓ ∧
        ((f = .sub3Seed ∧ p.off = o ∧ p.len = P.nodeHashSeedBits ℓ) ∨
          (f = .nodeMeta ∧
            p.off = o + P.nodeHashSeedBits ℓ ∧
            p.off + p.len = o + sub3NodeBits P (leafSubBitsOf P) ℓ))) := by
  intro P p o
  cases f <;> dsimp only [p, nodeSpanWith, o, sub3RelNodeOff, P] at hp ⊢
  · rcases hsp with rfl | rfl <;> cases hp
  · by_cases h3 : 3 ≤ ℓ
    · rw [ite_eq_left h3]
      refine Or.inr ⟨h3, Or.inr ⟨rfl, rfl, ?_⟩⟩
      dsimp only [sub3NodeBits, nodeInnerMetaBits]
      exact Nat.add_assoc _ _ _
    · rw [ite_eq_right h3] at hp
      split_ifs at hp
  · split_ifs with h3
    · exact Or.inr ⟨h3, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · cases hp
  · split_ifs at hp
  · split_ifs at hp

/-- The shared root-pool value array ends immediately at `payloadBaseOffOf h`. -/
theorem rootPoolVal_add_eq (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let fe := canonicalRootForestEnv h 0 0 (forestBitOffOf P)
    rootPoolValOff fe + P.rootValPoolCap * Nat.clog 2 P.valBound = payloadBaseOffOf h := by
  obtain ⟨-, -, -, -, -, hvp, -⟩ :=
    rootOff_le (canonicalRootForestEnv h 0 0 (forestBitOffOf (canonicalSchedule h)))
  exact hvp

private theorem inner_payload_rel_end_le (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ N u : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth) (hN : ℓ < N)
    (hu : u < (canonicalSchedule h).numNodes ℓ) :
    cumPayloadQuotBitsOf (canonicalSchedule h) ℓ +
      cumPayloadSlotsOf (canonicalSchedule h) ℓ * Nat.clog 2 (canonicalSchedule h).valBound +
      u * ((canonicalSchedule h).tableCap ℓ *
        (Nat.clog 2 ((canonicalSchedule h).quotUniv ℓ) +
          Nat.clog 2 (canonicalSchedule h).valBound)) +
      (canonicalSchedule h).tableCap ℓ *
        (Nat.clog 2 ((canonicalSchedule h).quotUniv ℓ) +
          Nat.clog 2 (canonicalSchedule h).valBound) ≤
    cumPayloadQuotBitsOf (canonicalSchedule h) N +
      cumPayloadSlotsOf (canonicalSchedule h) N * Nat.clog 2 (canonicalSchedule h).valBound := by
  have he := innerPayload_end_le h 0 0 h2 hlt hN ⟨u, hu⟩
  dsimp only [nodeInnerTableEnv, innerPayloadBits, innerSlotBits] at he ⊢
  omega

private theorem payload_slot_disj (h : ValidRegime U V n R p_min q_min p_max q_max)
    (sp : CoreRegion) {ℓ₁ ℓ₂ u₁ u₂ : ℕ}
    (h2₁ : 2 ≤ ℓ₁) (hd₁ : ℓ₁ ≤ (canonicalSchedule h).depth)
    (h2₂ : 2 ≤ ℓ₂) (hd₂ : ℓ₂ ≤ (canonicalSchedule h).depth)
    (hu₁ : u₁ < (canonicalSchedule h).numNodes ℓ₁) (hu₂ : u₂ < (canonicalSchedule h).numNodes ℓ₂)
    (hne : ℓ₁ ≠ ℓ₂ ∨ u₁ ≠ u₂) :
    Disjoint (nodeSpanWith h sp ℓ₁ u₁ .payload).bits (nodeSpanWith h sp ℓ₂ u₂ .payload).bits := by
  dsimp only [BitSpan.bits, nodeSpanWith]
  by_cases hlt₁ : ℓ₁ < (canonicalSchedule h).depth <;>
    by_cases hlt₂ : ℓ₂ < (canonicalSchedule h).depth <;>
    simp only [hlt₁, hlt₂, ↓reduceIte]
  · rcases Nat.lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
    · have he := inner_payload_rel_end_le h h2₁ hlt₁ hlt hu₁
      exact ico_disj_of_sep (by omega)
    · exact stride_disj (hne.resolve_left fun hc => hc rfl)
    · have he := inner_payload_rel_end_le h h2₂ hlt₂ hgt hu₂
      exact ico_disj_of_sep (by omega)
  · have he := inner_payload_rel_end_le h h2₁ hlt₁ hlt₁ hu₁
    exact ico_disj_of_sep (by omega)
  · have he := inner_payload_rel_end_le h h2₂ hlt₂ hlt₂ hu₂
    exact ico_disj_of_sep (by omega)
  · exact stride_disj (by omega)

private theorem nodeSpanWith_disjoint (h : ValidRegime U V n R p_min q_min p_max q_max)
    {sp : CoreRegion} (hsp : sp = .seeds ∨ sp = .altSeeds)
    {ℓ₁ ℓ₂ u₁ u₂ : ℕ} {f₁ f₂ : NodeSlot}
    (h2₁ : 2 ≤ ℓ₁) (hd₁ : ℓ₁ ≤ (canonicalSchedule h).depth)
    (h2₂ : 2 ≤ ℓ₂) (hd₂ : ℓ₂ ≤ (canonicalSchedule h).depth)
    (hu₁ : u₁ < (canonicalSchedule h).numNodes ℓ₁) (hu₂ : u₂ < (canonicalSchedule h).numNodes ℓ₂)
    (hne : (ℓ₁, u₁, f₁) ≠ (ℓ₂, u₂, f₂))
    (hp : (nodeSpanWith h sp ℓ₁ u₁ f₁).port = (nodeSpanWith h sp ℓ₂ u₂ f₂).port) :
    Disjoint (nodeSpanWith h sp ℓ₁ u₁ f₁).bits (nodeSpanWith h sp ℓ₂ u₂ f₂).bits := by
  let P := canonicalSchedule h
  rcases Nat.eq_zero_or_pos (nodeSpanWith h sp ℓ₁ u₁ f₁).len with hz | hl₁
  · exact ico_disj_of_sep (Or.inl hz)
  rcases Nat.eq_zero_or_pos (nodeSpanWith h sp ℓ₂ u₂ f₂).len with hz | hl₂
  · exact ico_disj_of_sep (Or.inr (Or.inl hz))
  by_cases hs3 : (nodeSpanWith h sp ℓ₁ u₁ f₁).port = .sub3
  · obtain ⟨h3₁, hc₁⟩ := (sub3_slot_spec h hsp hs3).resolve_left fun ⟨_, hz⟩ => by omega
    obtain ⟨h3₂, hc₂⟩ :=
      (sub3_slot_spec h hsp (hp.symm.trans hs3)).resolve_left fun ⟨_, hz⟩ => by omega
    have hns₁ : P.nodeHashSeedBits ℓ₁ ≤ sub3NodeBits P (leafSubBitsOf P) ℓ₁ := Nat.le_add_right _ _
    have hns₂ : P.nodeHashSeedBits ℓ₂ ≤ sub3NodeBits P (leafSubBitsOf P) ℓ₂ := Nat.le_add_right _ _
    refine ico_disj_of_sep ?_
    by_cases hlu : ℓ₁ = ℓ₂ ∧ u₁ = u₂
    · obtain ⟨rfl, rfl⟩ := hlu
      rcases hc₁ with ⟨rfl, ho₁, hln₁⟩ | ⟨rfl, ho₁, hln₁⟩ <;>
        rcases hc₂ with ⟨rfl, ho₂, hln₂⟩ | ⟨rfl, ho₂, hln₂⟩ <;>
        first | exact (hne rfl).elim | omega
    · have hsep := sub3RelNodeOff_sep P (u₁ := u₁) (u₂ := u₂) h3₁ hd₁ h3₂ hd₂ (by omega)
      dsimp only [P, sub3RelNodeOff] at hns₁ hns₂ hsep hc₁ hc₂
      rcases hc₁ with ⟨_, ho₁, hln₁⟩ | ⟨_, ho₁, hln₁⟩ <;>
        rcases hc₂ with ⟨_, ho₂, hln₂⟩ | ⟨_, ho₂, hln₂⟩ <;> omega
  · have hfeq : f₁ = f₂ := by
      cases f₁ <;> cases f₂ <;> (try rfl) <;> dsimp only [nodeSpanWith] at hp hs3 <;>
        (try split_ifs at hp hs3) <;>
        first | exact (hs3 rfl).elim | (rcases hsp with rfl | rfl <;> cases hp)
    subst hfeq
    have hlu : ℓ₁ ≠ ℓ₂ ∨ u₁ ≠ u₂ := by_contra fun hc =>
      hne (by rw [show ℓ₁ = ℓ₂ by omega, show u₁ = u₂ by omega])
    cases f₁ with
    | seed => exact seed_slot_disj P hd₁ hd₂ hu₁ hu₂ hlu
    | nodeMeta =>
      dsimp only [BitSpan.bits, nodeSpanWith] at hp hs3 ⊢
      by_cases h3₁ : 3 ≤ ℓ₁
      · exact (hs3 (by rw [ite_eq_left h3₁])).elim
      by_cases h3₂ : 3 ≤ ℓ₂
      · exact (hs3 (hp.trans (by rw [ite_eq_left h3₂]))).elim
      rw [ite_eq_right h3₁, ite_eq_right h3₂]
      obtain ⟨rfl, rfl⟩ : ℓ₁ = 2 ∧ ℓ₂ = 2 := ⟨by omega, by omega⟩
      by_cases hlt : 2 < (canonicalSchedule h).depth <;> simp only [hlt, ↓reduceIte]
      · exact stride_disj (by omega)
      · simpa only [Nat.zero_add] using stride_disj (b := 0) (u₁ := u₁) (u₂ := u₂) (by omega)
    | sub3Seed =>
      dsimp only [nodeSpanWith] at hs3
      split_ifs at hs3 <;> exact (hs3 rfl).elim
    | wait =>
      exact cum_slot_disj (levelWaitSliceBits P) hu₁ hu₂
        (ite_eq_left ⟨h2₁, hd₁⟩) (ite_eq_left ⟨h2₂, hd₂⟩) (fun he => he ▸ rfl) hlu
    | spillHdr =>
      dsimp only [BitSpan.bits, nodeSpanWith] at hl₁ hl₂ ⊢
      by_cases hlt₁ : ℓ₁ < (canonicalSchedule h).depth <;>
        by_cases hlt₂ : ℓ₂ < (canonicalSchedule h).depth <;>
        simp only [hlt₁, hlt₂, ↓reduceIte] at hl₁ hl₂ ⊢
      · exact (Nat.lt_irrefl 0 hl₁).elim
      · exact (Nat.lt_irrefl 0 hl₁).elim
      · exact (Nat.lt_irrefl 0 hl₂).elim
      · simpa only [Nat.zero_add] using stride_disj (b := 0) (u₁ := u₁) (u₂ := u₂) (by omega)
    | payload => exact payload_slot_disj h sp h2₁ hd₁ h2₂ hd₂ hu₁ hu₂ hlu

private theorem rootMeta_slot_bounds (h : ValidRegime U V n R p_min q_min p_max q_max)
    {u : ℕ} (hu : u < (canonicalSchedule h).numNodes 1) :
    let fe0 := canonicalRootForestEnv h 0 0 0
    u * (2 * fe0.ptrBits) + 2 * fe0.ptrBits ≤ rootSlicesOff fe0 ∧
    rootSlicesOff fe0 + u * oneSliceBits fe0 + oneSliceBits fe0 ≤ rootKeyArrOff fe0 ∧
    rootKeyArrOff fe0 + u * (fe0.tableCap1 * fe0.fpBits) + fe0.tableCap1 * fe0.fpBits ≤
      rootQuotArrOff fe0 ∧
    rootQuotArrOff fe0 + u * (fe0.tableCap1 * fe0.quot1Bits) + fe0.tableCap1 * fe0.quot1Bits ≤
      rootPoolOff fe0 := by
  intro fe0
  have hu' : u < fe0.numRoots := hu
  have h0 := StrideOmega.mul_add_le_of_lt (s := 2 * fe0.ptrBits) hu'
  have h1 := StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe0) hu'
  have h2 := StrideOmega.mul_add_le_of_lt (s := fe0.tableCap1 * fe0.fpBits) hu'
  have h3 := StrideOmega.mul_add_le_of_lt (s := fe0.tableCap1 * fe0.quot1Bits) hu'
  have h2m : 2 * fe0.numRoots * fe0.ptrBits = fe0.numRoots * (2 * fe0.ptrBits) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm]
  have hfp := Nat.mul_assoc fe0.numRoots fe0.tableCap1 fe0.fpBits
  have hqt := Nat.mul_assoc fe0.numRoots fe0.tableCap1 fe0.quot1Bits
  dsimp only [rootPoolOff, rootQuotArrOff, rootKeyArrOff, rootSlicesOff, rootHdrBits]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem rootSpanWith_disjoint (h : ValidRegime U V n R p_min q_min p_max q_max)
    {sp : CoreRegion} (hsp : sp = .seeds ∨ sp = .altSeeds)
    {u₁ u₂ : ℕ} {f₁ f₂ : RootSlot}
    (hu₁ : u₁ < (canonicalSchedule h).numNodes 1) (hu₂ : u₂ < (canonicalSchedule h).numNodes 1)
    (hne : (u₁, f₁) ≠ (u₂, f₂))
    (hp : (rootSpanWith h sp u₁ f₁).port = (rootSpanWith h sp u₂ f₂).port) :
    Disjoint (rootSpanWith h sp u₁ f₁).bits (rootSpanWith h sp u₂ f₂).bits := by
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨a0, a1, a2, -⟩ := rootMeta_slot_bounds h hu₁
  obtain ⟨b0, b1, b2, -⟩ := rootMeta_slot_bounds h hu₂
  obtain ⟨-, o1, o2, -⟩ := rootOff_le (canonicalRootForestEnv h 0 0 0)
  cases f₁ <;> cases f₂
  · exact seed_slot_disj P h1d h1d hu₁ hu₂ (Or.inr fun he => hne (he ▸ rfl))
  all_goals
    first
    | (dsimp only [BitSpan.bits, rootSpanWith]
       simpa only [Nat.zero_add] using
         stride_disj (b := 0) (u₁ := u₁) (u₂ := u₂) (fun he => hne (he ▸ rfl)))
    | exact stride_disj (fun he => hne (he ▸ rfl))
    | (dsimp only [BitSpan.bits, rootSpanWith]
       exact ico_disj_of_sep (by omega))
    | (rcases hsp with rfl | rfl <;> dsimp only [rootSpanWith] at hp <;> cases hp)

private theorem rootSpan_disj_nodeSpan (h : ValidRegime U V n R p_min q_min p_max q_max)
    {sp : CoreRegion} (hsp : sp = .seeds ∨ sp = .altSeeds)
    {u₁ ℓ u : ℕ} {fr : RootSlot} {fn : NodeSlot}
    (hu₁ : u₁ < (canonicalSchedule h).numNodes 1)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes ℓ)
    (hp : (rootSpanWith h sp u₁ fr).port = (nodeSpanWith h sp ℓ u fn).port) :
    Disjoint (rootSpanWith h sp u₁ fr).bits (nodeSpanWith h sp ℓ u fn).bits := by
  cases fr <;> cases fn
  · exact seed_slot_disj (canonicalSchedule h) (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      hℓ hu₁ hu (Or.inl (by omega))
  all_goals (rcases hsp with rfl | rfl <;>
    dsimp only [rootSpanWith, nodeSpanWith] at hp <;> (try split_ifs at hp) <;> cases hp)

private theorem nodeSpan_port_not_nonRep (h : ValidRegime U V n R p_min q_min p_max q_max)
    (ℓ u : ℕ) (f : NodeSlot) :
    (nodeSpanWith h .seeds ℓ u f).port ∉ nonRepStreamRegions := by
  cases f <;> dsimp only [nodeSpanWith, nonRepStreamRegions] <;> (try split_ifs) <;>
    simp only [Set.mem_ofPred_eq, CoreRegion.toFin] <;> decide

private theorem rootSpan_port_not_nonRep (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u₁ : ℕ) (f : RootSlot) :
    (rootSpanWith h .seeds u₁ f).port ∉ nonRepStreamRegions := by
  cases f <;>
    simp only [rootSpanWith, nonRepStreamRegions, Set.mem_ofPred_eq, CoreRegion.toFin] <;> decide

private theorem nodeSpan_port_ne_shared (h : ValidRegime U V n R p_min q_min p_max q_max)
    (ℓ u : ℕ) (f : NodeSlot) {rg : CoreRegion}
    (hrg : rg = .hdr ∨ rg = .tabs ∨ rg = .rootMeta ∨ rg = .rootPoolDir) :
    (nodeSpanWith h .seeds ℓ u f).port ≠ rg := by
  rcases hrg with rfl | rfl | rfl | rfl <;> cases f <;>
    dsimp only [nodeSpanWith] <;> (try split_ifs) <;> (try dsimp only) <;> decide

private theorem nodeSpan_disj_rootPoolVal (h : ValidRegime U V n R p_min q_min p_max q_max)
    (ℓ u : ℕ) (f : NodeSlot)
    (hp : (nodeSpanWith h .seeds ℓ u f).port = .valStore) :
    Disjoint (rootPoolValSpan h).bits (nodeSpanWith h .seeds ℓ u f).bits := by
  cases f with
  | payload =>
    dsimp only [BitSpan.bits, rootPoolValSpan, nodeSpanWith]
    split_ifs <;> dsimp only <;> exact ico_disj_of_sep (by omega)
  | seed | wait => cases hp
  | _ =>
    dsimp only [nodeSpanWith] at hp
    split_ifs at hp

private theorem seed_span_fit (h : ValidRegime U V n R p_min q_min p_max q_max)
    {sp : CoreRegion} (hsp : sp = .seeds ∨ sp = .altSeeds)
    {ℓ u : ℕ} (hℓ : ℓ ≤ (canonicalSchedule h).depth) (hu : u < (canonicalSchedule h).numNodes ℓ) :
    let P := canonicalSchedule h
    coreStreamCut h sp.toFin.val +
        ((∑ j ∈ Finset.range ℓ, levelSeedSliceBits P j) + u * P.nodeHashSeedBits ℓ) +
        P.nodeHashSeedBits ℓ ≤
      coreStreamCut h (sp.toFin.val + 1) := by
  obtain ⟨hA, hB⟩ := seedBaseOffOf_add_nodeHashSeedBits_le (canonicalSchedule h) hℓ hu
  rcases hsp with rfl | rfl
  · change seedRegionOffOf _ + _ + _ ≤ altSeedRegionOffOf _
    dsimp only [seedBaseOffOf] at hA
    omega
  · change altSeedRegionOffOf _ + _ + _ ≤ waitRegionOffOf _
    dsimp only [altSeedBaseOffOf] at hB
    omega

/-- Canonical root-forest section offsets shift linearly by `fbo` and are independent of `w` and
`sb`. -/
theorem rootOff_shift (h : ValidRegime U V n R p_min q_min p_max q_max) (w sb fbo : ℕ) :
    let fe := canonicalRootForestEnv h w sb fbo
    let fe0 := canonicalRootForestEnv h 0 0 0
    rootSlicesOff fe = fbo + rootSlicesOff fe0 ∧
    rootKeyArrOff fe = fbo + rootKeyArrOff fe0 ∧
    rootQuotArrOff fe = fbo + rootQuotArrOff fe0 ∧
    rootPoolOff fe = fbo + rootPoolOff fe0 := by
  dsimp only [rootPoolOff, rootQuotArrOff, rootKeyArrOff, rootSlicesOff, rootHdrBits,
    oneSliceBits, canonicalRootForestEnv]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Every canonical `rootSpanWith` slot for `u₁ < numNodes 1` fits inside its host `coreStreamCut`
interval. -/
theorem rootSpanWith_fit (h : ValidRegime U V n R p_min q_min p_max q_max)
    {seedPort : CoreRegion} (hsp : seedPort = .seeds ∨ seedPort = .altSeeds)
    {u₁ : ℕ} (hu : u₁ < (canonicalSchedule h).numNodes 1) (f : RootSlot) :
    let p := rootSpanWith h seedPort u₁ f
    coreStreamCut h p.port.toFin.val + p.off + p.len ≤
      coreStreamCut h (p.port.toFin.val + 1) := by
  let P := canonicalSchedule h
  obtain ⟨b0, b1, b2, b3⟩ := rootMeta_slot_bounds h hu
  obtain ⟨-, o1, o2, o3, -⟩ := rootOff_le (canonicalRootForestEnv h 0 0 0)
  obtain ⟨-, -, -, hs_p⟩ := rootOff_shift h 0 0 (forestBitOffOf P)
  cases f with
  | seed => exact seed_span_fit h hsp (Nat.one_le_of_lt P.two_le_depth) hu
  | _ =>
    dsimp only [rootSpanWith]
    change forestBitOffOf P + _ + _ ≤
      rootPoolOff (canonicalRootForestEnv h 0 0 (forestBitOffOf P))
    omega

private theorem sub3_slot_fit (h : ValidRegime U V n R p_min q_min p_max q_max)
    {sp : CoreRegion} (hsp : sp = .seeds ∨ sp = .altSeeds)
    {ℓ u : ℕ} (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes ℓ) {f : NodeSlot}
    (hs3 : (nodeSpanWith h sp ℓ u f).port = .sub3) :
    coreStreamCut h (nodeSpanWith h sp ℓ u f).port.toFin.val +
        (nodeSpanWith h sp ℓ u f).off + (nodeSpanWith h sp ℓ u f).len ≤
      coreStreamCut h ((nodeSpanWith h sp ℓ u f).port.toFin.val + 1) := by
  let P := canonicalSchedule h
  rw [hs3]
  rcases sub3_slot_spec h hsp hs3 with ⟨ho, hl⟩ | ⟨h3, hc⟩
  · rw [ho, hl, Nat.add_zero, Nat.add_zero]
    exact coreStreamCut_mono h (Nat.le_succ CoreRegion.sub3.toFin.val)
  · obtain ⟨-, -, hhi⟩ := sub3_node_bounds P h3 hℓ ⟨u, hu⟩
    have hns : P.nodeHashSeedBits ℓ ≤ sub3NodeBits P (leafSubBitsOf P) ℓ := Nat.le_add_right _ _
    change sub3BaseOffOf P + _ + _ ≤ leafSub2BaseOffOf P
    dsimp only [P, sub3RelNodeOff, sub3NodeOff] at hhi hns hc ⊢
    rcases hc with ⟨_, ho, hl⟩ | ⟨_, ho, hl⟩ <;> omega

/-- Every canonical `nodeSpanWith` slot for `2 ≤ ℓ ≤ depth` and `u < numNodes ℓ` fits inside its
host `coreStreamCut` interval. -/
theorem nodeSpanWith_fit (h : ValidRegime U V n R p_min q_min p_max q_max)
    {seedPort : CoreRegion} (hsp : seedPort = .seeds ∨ seedPort = .altSeeds)
    {ℓ u : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes ℓ) (f : NodeSlot) :
    let p := nodeSpanWith h seedPort ℓ u f
    coreStreamCut h p.port.toFin.val + p.off + p.len ≤
      coreStreamCut h (p.port.toFin.val + 1) := by
  intro p
  let P := canonicalSchedule h
  by_cases hs3 : p.port = .sub3
  · exact sub3_slot_fit h hsp hℓ hu hs3
  · cases f with
    | seed => exact seed_span_fit h hsp hℓ hu
    | nodeMeta =>
      dsimp only [p, nodeSpanWith] at hs3 ⊢
      by_cases h3 : 3 ≤ ℓ
      · exact (hs3 (by rw [ite_eq_left h3])).elim
      rw [ite_eq_right h3]
      split_ifs with hlt
      · have hm := level_slot_end_le (b := metaRegionOffOf P) (levelInnerMetaSliceBits P)
          hlt hu (ite_eq_left ⟨by omega, hlt⟩)
        change metaRegionOffOf P + _ + _ ≤ sub3BaseOffOf P
        dsimp only [P, sub3BaseOffOf] at hm ⊢
        omega
      · obtain rfl : ℓ = (canonicalSchedule h).depth := by omega
        have hm := StrideOmega.mul_add_le_of_lt (s := leafSubBitsOf P) hu
        change leafSub2BaseOffOf P + _ + _ ≤ leafSpillHdrBaseOffOf P
        dsimp only [P, leafSpillHdrBaseOffOf, leafSub2BitsOf] at hm ⊢
        rw [ite_eq_left (Nat.lt_of_not_ge h3)]
        omega
    | sub3Seed =>
      dsimp only [p, nodeSpanWith] at hs3
      split_ifs at hs3 <;> exact (hs3 rfl).elim
    | wait =>
      have hw := (waitSlice_bounds_canonical P 0 0 ℓ h2 hℓ ⟨u, hu⟩).2
      dsimp only [p, P, nodeSpanWith, nodeWaitEnv, waitBaseOffOf, waitSliceBits,
        nodeWaitSliceBits] at hw ⊢
      change waitRegionOffOf (canonicalSchedule h) + _ + _ ≤ metaRegionOffOf (canonicalSchedule h)
      omega
    | spillHdr =>
      dsimp only [p, nodeSpanWith]
      split_ifs with hlt
      · simp only [Nat.add_zero]
        exact coreStreamCut_mono h (Nat.le_succ CoreRegion.leafSpill.toFin.val)
      · obtain rfl : ℓ = (canonicalSchedule h).depth := by omega
        exact (Nat.add_assoc _ _ _).le.trans
          (Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt hu) _)
    | payload =>
      have hvp := rootPoolVal_add_eq h
      obtain ⟨-, -, hsl⟩ := valStore_subregion_le h
      dsimp only [p, nodeSpanWith]
      split_ifs with hlt <;>
        change rootPoolValOff (canonicalRootForestEnv h 0 0 (forestBitOffOf P)) + _ + _ ≤
          layoutTotalBits h - 1
      · have hp := (innerPayload_bounds_canonical h 0 0 ℓ h2 hlt ⟨u, hu⟩).2
        dsimp only [P, nodeInnerTableEnv, innerPayloadBits, innerSlotBits] at hp hvp hsl ⊢
        omega
      · obtain rfl : ℓ = (canonicalSchedule h).depth := by omega
        have hm := StrideOmega.mul_add_le_of_lt
          (s := leafN P * Spillover.memBits (leafX P) (leafN P)) hu
        dsimp only [P, layoutTotalBits, leafSlotsBaseOffOf] at hm hvp ⊢
        omega

/-- At an inner node `(ℓ, u)` (`ℓ < depth`), the global bitstream offset and length of
`nodeSpanWith ... .nodeMeta` match `nodeInnerTableEnv`'s `metaBitOff` and `nodeInnerMetaBits`
across both `ℓ < 3` and `3 ≤ ℓ`. -/
theorem nodeSpan_inner_nodeMeta_eq (h : ValidRegime U V n R p_min q_min p_max q_max)
    (seedPort : CoreRegion) (w streamBase : ℕ) {ℓ : ℕ}
    (hlt : ℓ < (canonicalSchedule h).depth) (u : ℕ) :
    let P := canonicalSchedule h
    let p := nodeSpanWith h seedPort ℓ u .nodeMeta
    coreStreamCut h p.port.toFin.val + p.off =
        (nodeInnerTableEnv h w streamBase ℓ u).metaBitOff ∧
      p.len = nodeInnerMetaBits P ℓ := by
  dsimp only [nodeSpanWith, nodeInnerTableEnv]
  by_cases h3 : 3 ≤ ℓ
  · rw [ite_eq_left h3, ite_eq_left hlt, ite_eq_right (Nat.not_lt.mpr h3)]
    refine ⟨?_, rfl⟩
    change sub3BaseOffOf (canonicalSchedule h) + _ = _
    dsimp only [sub3NodeOff]
    omega
  · rw [ite_eq_right h3, ite_eq_left hlt, ite_eq_left (Nat.lt_of_not_ge h3)]
    refine ⟨?_, rfl⟩
    change metaRegionOffOf (canonicalSchedule h) + _ = _
    dsimp only [metaBaseOffOf]
    omega

/-- At a leaf `u`, the global bitstream offset and length of `nodeSpanWith ... .nodeMeta` match
`leafSubBitOff` and `leafSubBitsOf` across both `depth < 3` and `3 ≤ depth`. -/
theorem nodeSpan_leaf_nodeMeta_eq (h : ValidRegime U V n R p_min q_min p_max q_max)
    (seedPort : CoreRegion) (w base : ℕ)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let p := nodeSpanWith h seedPort P.depth u.val .nodeMeta
    coreStreamCut h p.port.toFin.val + p.off =
        leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val ∧
      p.len = leafSubBitsOf P := by
  intro P p
  dsimp only [p, nodeSpanWith, P]
  by_cases h3 : 3 ≤ (canonicalSchedule h).depth
  · obtain ⟨heq, -, -⟩ := leafSub_eq_ge3 (w := w) (base := base) h h3 u
    rw [ite_eq_left h3, ite_eq_right (Nat.lt_irrefl _)]
    refine ⟨?_, rfl⟩
    change sub3BaseOffOf (canonicalSchedule h) + _ = _
    dsimp only [sub3NodeOff] at heq ⊢
    omega
  · rw [ite_eq_right h3, ite_eq_right (Nat.lt_irrefl _)]
    dsimp only [CoreRegion.toFin, coreStreamCut, leafSubBitOff, TreeLayout.leafStageEnv,
      canonicalTreeLayout, canonicalMinimapReplaceLayout, mkCanonicalDfsEnv]
    rw [ite_eq_left (Nat.lt_of_not_ge h3)]
    exact ⟨rfl, rfl⟩

/-! ### Recursive slot resolution and `BitLayout` constructors -/

private theorem resolve_spec {P : TreeSchedule} :
    ∀ {l : ℕ} (s : SubtreeSlot P l) (_ : l ≤ P.depth) (u : Fin (P.numNodes l)),
      let (j, v, _) := s.resolve u
      l ≤ j ∧ j ≤ P.depth ∧ ∃ hv : v < P.numNodes j, P.InSubtree l u j ⟨v, hv⟩
  | _, .here _, hl, u => ⟨le_rfl, hl, u.isLt, P.inSubtree_refl u⟩
  | l, .child hlt b s, _, u => by
    have ih := resolve_spec s hlt (P.childNodeEquiv l (u, b))
    dsimp only [SubtreeSlot.resolve]
    rcases hs : s.resolve (P.childNodeEquiv l (u, b)) with ⟨j, v, f⟩
    rw [hs] at ih
    obtain ⟨h1, h2, hv, hin⟩ := ih
    exact ⟨(Nat.le_succ l).trans h1, h2, hv, (P.inSubtree_step_iff u ⟨v, hv⟩).mpr (Or.inr ⟨b, hin⟩)⟩

private theorem resolve_injective {P : TreeSchedule} :
    ∀ {l : ℕ} (u : Fin (P.numNodes l)) {s₁ s₂ : SubtreeSlot P l},
      s₁.resolve u = s₂.resolve u → s₁ = s₂
  | _, _, .here _, .here _, he => by
    dsimp only [SubtreeSlot.resolve] at he
    cases he
    rfl
  | l, u, .here _, .child hlt b s₂, he => by
    have sp := resolve_spec s₂ hlt (P.childNodeEquiv l (u, b))
    dsimp only [SubtreeSlot.resolve] at he
    rw [← he] at sp
    exact absurd sp.1 (Nat.not_succ_le_self l)
  | l, u, .child hlt b s₁, .here _, he => by
    have sp := resolve_spec s₁ hlt (P.childNodeEquiv l (u, b))
    dsimp only [SubtreeSlot.resolve] at he
    rw [he] at sp
    exact absurd sp.1 (Nat.not_succ_le_self l)
  | l, u, .child hlt₁ b₁ s₁, .child hlt₂ b₂ s₂, he => by
    dsimp only [SubtreeSlot.resolve] at he
    have sp₁ := resolve_spec s₁ hlt₁ (P.childNodeEquiv l (u, b₁))
    have sp₂ := resolve_spec s₂ hlt₂ (P.childNodeEquiv l (u, b₂))
    rcases hr : s₁.resolve (P.childNodeEquiv l (u, b₁)) with ⟨j, v, f⟩
    rw [hr] at sp₁
    rw [← he, hr] at sp₂
    obtain ⟨-, -, _, ⟨_, ha₁⟩⟩ := sp₁
    obtain ⟨-, -, _, ⟨_, ha₂⟩⟩ := sp₂
    have hb : b₁ = b₂ := (Prod.mk.inj ((P.childNodeEquiv l).injective (ha₁.symm.trans ha₂))).2
    subst hb
    exact congrArg (SubtreeSlot.child hlt₁ b₁)
      (resolve_injective (P.childNodeEquiv l (u, b₁)) he)

private theorem resolve_span_disj (h : ValidRegime U V n R p_min q_min p_max q_max)
    {sp : CoreRegion} (hsp : sp = .seeds ∨ sp = .altSeeds)
    {l₁ l₂ : ℕ} (h2₁ : 2 ≤ l₁) (hl₁ : l₁ ≤ (canonicalSchedule h).depth)
    (h2₂ : 2 ≤ l₂) (hl₂ : l₂ ≤ (canonicalSchedule h).depth)
    {u₁ : Fin ((canonicalSchedule h).numNodes l₁)} {u₂ : Fin ((canonicalSchedule h).numNodes l₂)}
    {s₁ : SubtreeSlot (canonicalSchedule h) l₁} {s₂ : SubtreeSlot (canonicalSchedule h) l₂}
    (hne : s₁.resolve u₁ ≠ s₂.resolve u₂) :
    let p₁ := match s₁.resolve u₁ with | (j, v, f) => nodeSpanWith h sp j v f
    let p₂ := match s₂.resolve u₂ with | (j, v, f) => nodeSpanWith h sp j v f
    p₁.port = p₂.port → Disjoint p₁.bits p₂.bits := by
  have q₁ := resolve_spec s₁ hl₁ u₁
  have q₂ := resolve_spec s₂ hl₂ u₂
  dsimp only
  rcases hr₁ : s₁.resolve u₁ with ⟨j₁, v₁, f₁⟩
  rcases hr₂ : s₂.resolve u₂ with ⟨j₂, v₂, f₂⟩
  rw [hr₁] at q₁ hne
  rw [hr₂] at q₂ hne
  obtain ⟨a₁, b₁, hv₁, -⟩ := q₁
  obtain ⟨a₂, b₂, hv₂, -⟩ := q₂
  exact nodeSpanWith_disjoint h hsp (h2₁.trans a₁) b₁ (h2₂.trans a₂) b₂ hv₁ hv₂ hne

private theorem offSpine_resolve_spec {P : TreeSchedule} {l₀ : ℕ} (hl : l₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes l₀)) (k : OffSpineSlot P l₀ u₀) :
    let c := P.childNodeEquiv k.lvl (P.ancestorAt k.hlt.le u₀, k.branch)
    let (m, x, _) := k.slot.resolve c
    ∃ (hm : k.lvl + 1 ≤ m) (_ : m ≤ P.depth) (hx : x < P.numNodes m),
      P.ancestorAt hm ⟨x, hx⟩ = c ∧
      P.ancestorAt hm ⟨x, hx⟩ ≠ P.ancestorAt k.hlt u₀ ∧
      P.ancestorAt ((Nat.le_succ k.lvl).trans hm) ⟨x, hx⟩ = P.ancestorAt k.hlt.le u₀ := by
  intro c
  have sp := resolve_spec k.slot (k.hlt.trans_le hl) c
  rcases hr : k.slot.resolve c with ⟨m, x, f⟩
  rw [hr] at sp
  obtain ⟨hm, hmd, hx, ⟨_, hanc⟩⟩ := sp
  refine ⟨hm, hmd, hx, hanc, fun heq => k.hne ?_, ?_⟩
  · have hcb := congrArg (P.childBranch k.lvl) (hanc.symm.trans heq)
    rwa [P.childBranch_childNodeEquiv] at hcb
  · rw [← P.ancestorAt_trans (Nat.le_succ k.lvl) hm ⟨x, hx⟩, hanc, P.ancestorAt_le_succ,
      P.parentNode_childNodeEquiv]

private theorem offSpine_resolve_ne {P : TreeSchedule} {l₀ : ℕ} (hl : l₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes l₀)) {k₁ k₂ : OffSpineSlot P l₀ u₀} (hne : k₁ ≠ k₂) :
    k₁.slot.resolve (P.childNodeEquiv k₁.lvl (P.ancestorAt k₁.hlt.le u₀, k₁.branch)) ≠
      k₂.slot.resolve (P.childNodeEquiv k₂.lvl (P.ancestorAt k₂.hlt.le u₀, k₂.branch)) := by
  intro heq
  have p₁ := offSpine_resolve_spec hl u₀ k₁
  have p₂ := offSpine_resolve_spec hl u₀ k₂
  rcases hr : k₁.slot.resolve (P.childNodeEquiv k₁.lvl (P.ancestorAt k₁.hlt.le u₀, k₁.branch)) with
    ⟨m, x, f⟩
  dsimp only at p₁ p₂
  rw [hr] at p₁
  rw [← heq, hr] at p₂
  obtain ⟨hm₁, -, hx, ha₁, hne₁, hp₁⟩ := p₁
  obtain ⟨hm₂, -, _, ha₂, hne₂, hp₂⟩ := p₂
  rcases Nat.lt_trichotomy k₁.lvl k₂.lvl with hlt | hle | hgt
  · refine hne₁ ?_
    rw [← P.ancestorAt_trans hlt ((Nat.le_succ k₂.lvl).trans hm₂) ⟨x, hx⟩, hp₂, P.ancestorAt_trans]
  · rcases k₁ with ⟨j, h1₁, hlt₁, b₁, hn₁, s₁⟩
    rcases k₂ with ⟨j', h1₂, hlt₂, b₂, hn₂, s₂⟩
    dsimp only at hle
    subst hle
    have hb : b₁ = b₂ := (Prod.mk.inj ((P.childNodeEquiv j).injective (ha₁.symm.trans ha₂))).2
    subst hb
    have hs := resolve_injective _ heq
    subst hs
    exact hne rfl
  · refine hne₂ ?_
    rw [← P.ancestorAt_trans hgt ((Nat.le_succ k₁.lvl).trans hm₁) ⟨x, hx⟩, hp₁, P.ancestorAt_trans]

/-- Pairwise-disjoint `BitLayout` for the subtree rooted at `(l, u)` (`2 ≤ l ≤ depth`) with hash
seeds placed on `seedPort`. -/
@[expose] def subtreeLayoutWith (h : ValidRegime U V n R p_min q_min p_max q_max)
    (seedPort : CoreRegion) (hsp : seedPort = .seeds ∨ seedPort = .altSeeds)
    (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes l)) :
    BitLayout CoreRegion (SubtreeSlot (canonicalSchedule h) l) where
  span s := match s.resolve u with | (j, v, f) => nodeSpanWith h seedPort j v f
  disjoint _ _ hne hp := by
    exact resolve_span_disj h hsp h2 hl h2 hl (fun he => hne (resolve_injective u he)) hp

private theorem root_disj_subtree_span (h : ValidRegime U V n R p_min q_min p_max q_max)
    {sp : CoreRegion} (hsp : sp = .seeds ∨ sp = .altSeeds)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (f : RootSlot)
    (b : Fin (2 ^ (canonicalSchedule h).branchBits 1)) (s : SubtreeSlot (canonicalSchedule h) 2) :
    let P := canonicalSchedule h
    let q := (subtreeLayoutWith h sp hsp 2 le_rfl P.two_le_depth
      (P.childNodeEquiv 1 (u₁, b))).span s
    (rootSpanWith h sp u₁.val f).port = q.port →
      Disjoint (rootSpanWith h sp u₁.val f).bits q.bits := by
  intro P q hpe
  have ps := resolve_spec s P.two_le_depth (P.childNodeEquiv 1 (u₁, b))
  dsimp only [q, subtreeLayoutWith] at hpe ⊢
  rcases hr : s.resolve (P.childNodeEquiv 1 (u₁, b)) with ⟨m, v, g⟩
  rw [hr] at ps hpe
  obtain ⟨hm2, hmd, hv, -⟩ := ps
  exact rootSpan_disj_nodeSpan h hsp u₁.isLt hm2 hmd hv hpe

/-- Pairwise-disjoint `BitLayout` for level-1 root `u₁` and all of its level-2 child subtrees. -/
@[expose] def rootSubtreeLayoutWith (h : ValidRegime U V n R p_min q_min p_max q_max)
    (seedPort : CoreRegion) (hsp : seedPort = .seeds ∨ seedPort = .altSeeds)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    BitLayout CoreRegion (RootSubtreeSlot (canonicalSchedule h)) where
  span
    | .root f => rootSpanWith h seedPort u₁.val f
    | .child b s =>
      let P := canonicalSchedule h
      (subtreeLayoutWith h seedPort hsp 2 le_rfl P.two_le_depth
        (P.childNodeEquiv 1 (u₁, b))).span s
  disjoint i j hne hp := by
    let P := canonicalSchedule h
    cases i with
    | root f₁ =>
      cases j with
      | root f₂ =>
        exact rootSpanWith_disjoint h hsp u₁.isLt u₁.isLt
          (fun he => hne (congrArg RootSubtreeSlot.root (Prod.mk.inj he).2)) hp
      | child b s => exact root_disj_subtree_span h hsp u₁ f₁ b s hp
    | child b₁ s₁ =>
      cases j with
      | root f₂ => exact (root_disj_subtree_span h hsp u₁ f₂ b₁ s₁ hp.symm).symm
      | child b₂ s₂ =>
        refine resolve_span_disj h hsp le_rfl P.two_le_depth le_rfl P.two_le_depth (fun he => ?_) hp
        have hc := resolve_injective u₁
          (s₁ := .child P.two_le_depth b₁ s₁) (s₂ := .child P.two_le_depth b₂ s₂) he
        cases hc
        exact hne rfl

/-- Pairwise-disjoint `BitLayout` for the strict ancestor spine of `(l₀, u₀)`
(`2 ≤ l₀ ≤ depth`). -/
@[expose] def ancSpineLayoutWith (h : ValidRegime U V n R p_min q_min p_max q_max)
    (seedPort : CoreRegion) (hsp : seedPort = .seeds ∨ seedPort = .altSeeds)
    (l₀ : ℕ) (h2 : 2 ≤ l₀) (hl : l₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes l₀)) :
    BitLayout CoreRegion (AncSpineSlot l₀) where
  span
    | .root f =>
      rootSpanWith h seedPort ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2) u₀).val f
    | .inner j _ hlt f =>
      nodeSpanWith h seedPort j ((canonicalSchedule h).ancestorAt hlt.le u₀).val f
  disjoint i j hne hp := by
    cases i with
    | root f₁ =>
      cases j with
      | root f₂ =>
        exact rootSpanWith_disjoint h hsp (Fin.isLt _) (Fin.isLt _)
          (fun he => hne (congrArg AncSpineSlot.root (Prod.mk.inj he).2)) hp
      | inner _ h2₂ hlt₂ _ =>
        exact rootSpan_disj_nodeSpan h hsp (Fin.isLt _) h2₂ (hlt₂.le.trans hl) (Fin.isLt _) hp
    | inner _ h2₁ hlt₁ _ =>
      cases j with
      | root _ =>
        exact (rootSpan_disj_nodeSpan h hsp (Fin.isLt _) h2₁ (hlt₁.le.trans hl)
          (Fin.isLt _) hp.symm).symm
      | inner _ h2₂ hlt₂ _ =>
        refine nodeSpanWith_disjoint h hsp h2₁ (hlt₁.le.trans hl) h2₂ (hlt₂.le.trans hl)
          (Fin.isLt _) (Fin.isLt _) (fun he => ?_) hp
        obtain ⟨rfl, he'⟩ := Prod.mk.inj he
        obtain ⟨-, rfl⟩ := Prod.mk.inj he'
        exact hne rfl

/-- Pairwise-disjoint `BitLayout` for all sibling subtrees branching off the spine from level `1`
to `(l₀, u₀)` (`l₀ ≤ depth`). -/
@[expose] def offSpineLayoutWith (h : ValidRegime U V n R p_min q_min p_max q_max)
    (seedPort : CoreRegion) (hsp : seedPort = .seeds ∨ seedPort = .altSeeds)
    (l₀ : ℕ) (hl : l₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes l₀)) :
    BitLayout CoreRegion (OffSpineSlot (canonicalSchedule h) l₀ u₀) where
  span k :=
    let P := canonicalSchedule h
    (subtreeLayoutWith h seedPort hsp (k.lvl + 1) (Nat.succ_le_succ k.h1) (k.hlt.trans_le hl)
      (P.childNodeEquiv k.lvl (P.ancestorAt k.hlt.le u₀, k.branch))).span k.slot
  disjoint k₁ k₂ hne hp := by
    exact resolve_span_disj h hsp (Nat.succ_le_succ k₁.h1) (k₁.hlt.trans_le hl)
      (Nat.succ_le_succ k₂.h1) (k₂.hlt.trans_le hl) (offSpine_resolve_ne hl u₀ hne) hp

/-- Every span of `offSpineLayoutWith` is disjoint from any footprint lifted along
`subtreeLayoutWith` at the same focus node `(l₀, u₀)`. -/
theorem offSpine_disj_subtree (h : ValidRegime U V n R p_min q_min p_max q_max)
    {seedPort : CoreRegion} (hsp : seedPort = .seeds ∨ seedPort = .altSeeds)
    {l₀ : ℕ} (h2 : 2 ≤ l₀) (hl : l₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes l₀))
    (G : StoreFootprint (SubtreeSlot (canonicalSchedule h) l₀))
    (k : OffSpineSlot (canonicalSchedule h) l₀ u₀) :
    Disjoint
      ((offSpineLayoutWith h seedPort hsp l₀ hl u₀).span k).bits
      (((subtreeLayoutWith h seedPort hsp l₀ h2 hl u₀).lift G).bits
        ((offSpineLayoutWith h seedPort hsp l₀ hl u₀).span k).port) := by
  let P := canonicalSchedule h
  let c := P.childNodeEquiv k.lvl (P.ancestorAt k.hlt.le u₀, k.branch)
  refine Set.disjoint_left.mpr fun _ hi ⟨s, j, hport, hj, _, heq⟩ => ?_
  have hrne : k.slot.resolve c ≠ s.resolve u₀ := fun hre => by
    have pk := offSpine_resolve_spec hl u₀ k
    have ps := resolve_spec s hl u₀
    rcases hr : k.slot.resolve c with ⟨m, x, f⟩
    dsimp only [c, P] at hr hre pk
    rw [hr] at pk
    rw [← hre, hr] at ps
    obtain ⟨_, -, hx, -, hne_a, -⟩ := pk
    obtain ⟨-, -, _, ⟨hlm, ha_s⟩⟩ := ps
    exact hne_a (by rw [← P.ancestorAt_trans k.hlt hlm ⟨x, hx⟩, ha_s])
  have hd := resolve_span_disj h hsp (Nat.succ_le_succ k.h1) (k.hlt.trans_le hl) h2 hl hrne
    hport.symm
  exact Set.disjoint_left.mp hd hi
    ⟨(Nat.le_add_right _ _).trans heq.symm.le, heq.le.trans_lt (Nat.add_lt_add_left hj _)⟩

end Spans

/-! ## Section 2: Recursive `AddressSpaceStore` Representation Invariants -/

/-- Zero-based `AddressSpaceStore NodeSlot` representation of an inner node `nd : P.InnerNode ℓ`
(`2 ≤ ℓ < P.depth`), including its mirrored `sub3Seed` slice when `3 ≤ ℓ`. -/
structure InnerNodeRep (P : TreeSchedule) (w ℓ : ℕ) (nd : P.InnerNode ℓ)
    (v : AddressSpaceStore NodeSlot) : Prop where
  /-- Primary (or alternate) hash seed extracted from `.seed`. -/
  seed_eq : nd.seed = extractNodeSeed P ℓ 0 0 P.cap w ((v .seed).packWords w)
  /-- Authoritative SWAR slot-metadata word in `.nodeMeta`. -/
  metaRep : InnerTableMetaRep ⟨w, 0, 0, 0, P.tableCap ℓ, P.idBits ℓ, 0, 0⟩
    nd.table.tableMeta ((v .nodeMeta).packWords w)
  /-- Quotient field fits in one machine word. -/
  quotBits_le_w : Nat.clog 2 (P.quotUniv ℓ) ≤ w
  /-- Value field fits in one machine word. -/
  valBits_le_w : Nat.clog 2 P.valBound ≤ w
  /-- Active slot `i` stores its quotient in `.payload`. -/
  quot_eq : ∀ i : Fin (P.tableCap ℓ), (nd.table.tableMeta.slots i).isSome →
    (v .payload).readBits
      (i.val * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound))
      (Nat.clog 2 (P.quotUniv ℓ)) = (nd.table.payload i).1.val
  /-- Active slot `i` stores its value in `.payload`. -/
  val_eq : ∀ i : Fin (P.tableCap ℓ), (nd.table.tableMeta.slots i).isSome →
    (v .payload).readBits
      (i.val * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound) + Nat.clog 2 (P.quotUniv ℓ))
      (Nat.clog 2 P.valBound) = (nd.table.payload i).2.val
  /-- Mirrored hash seed in `.sub3Seed` when `3 ≤ ℓ`. -/
  sub3Seed_eq : 3 ≤ ℓ →
    nd.seed = extractNodeSeed P ℓ 0 0 P.cap w ((v .sub3Seed).packWords w)
  /-- Waiting list stored in `.wait`. -/
  waitRep : WaitingListRep
    ⟨w, 0, 0, P.waitCap ℓ, Nat.clog 2 (P.waitCap ℓ + 1), P.idBits ℓ, P.idBits (ℓ - 1)⟩
    nd.wait ((v .wait).packWords w)

/-- Zero-based `AddressSpaceStore NodeSlot` representation of a leaf node `ln : P.LeafNode`,
including its mirrored `sub3Seed` slice when `3 ≤ P.depth`. -/
structure LeafNodeRep (P : TreeSchedule) (w : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ln : P.LeafNode) (v : AddressSpaceStore NodeSlot) : Prop where
  /-- Primary (or alternate) hash seed extracted from `.seed`. -/
  seed_eq : ln.leafMeta.seed =
    extractNodeSeed P P.depth 0 0 P.cap w ((v .seed).packWords w)
  /-- Leaf minimap encoding is well-formed under `scheme`. -/
  wf : Minimap.WellFormed le_rfl scheme ln.toFixedEncoded
  /-- Leaf subset index stored in `.nodeMeta`. -/
  sub_eq : (v .nodeMeta).readBits 0 (leafSubBitsOf P) =
    ln.toFixedEncoded.header.val / leafSpillRadix P ^ leafN P
  /-- Leaf spillover-vector header stored in `.spillHdr`. -/
  spill_eq : (v .spillHdr).readBits 0 (leafSpillHdrBitsOf P) =
    ln.toFixedEncoded.header.val % leafSpillRadix P ^ leafN P
  /-- Packed leaf spillover slots stored in `.payload`. -/
  slots_eq : ∀ b : Fin (leafN P),
    let mSp := Spillover.memBits (leafX P) (leafN P)
    readLeafSlotVal 0 (b.val * mSp) mSp w ((v .payload).packWords w) =
      (ln.toFixedEncoded.slots b).val
  /-- Mirrored hash seed in `.sub3Seed` when `3 ≤ P.depth`. -/
  sub3Seed_eq : 3 ≤ P.depth →
    ln.leafMeta.seed = extractNodeSeed P P.depth 0 0 P.cap w ((v .sub3Seed).packWords w)
  /-- Leaf waiting list stored in `.wait`. -/
  waitRep : WaitingListRep
    ⟨w, 0, 0, P.waitCap P.depth, Nat.clog 2 (P.waitCap P.depth + 1),
      P.idBits P.depth, P.idBits (P.depth - 1)⟩
    ln.leafMeta.wait ((v .wait).packWords w)

/-- Zero-based `AddressSpaceStore RootSlot` representation of a level-1 root node `rn` with active
dense-array count `tc` and abstract shared-pool value row `row`. -/
structure RootNodeRep (P : TreeSchedule) (w : ℕ) (rn : P.RootNode) (tc : ℕ)
    (v : AddressSpaceStore RootSlot) (row : ℕ → ℕ) : Prop where
  /-- Primary (or alternate) level-1 hash seed extracted from `.seed`. -/
  seed_eq : rn.seed = extractNodeSeed P 1 0 0 P.cap w ((v .seed).packWords w)
  /-- Stored active count matches `tc`. -/
  count_eq : (v .hdr).readBits 0 (ptrBitsOf P) = tc
  /-- Active count fits in `P.tableCap 1`. -/
  count_le : tc ≤ P.tableCap 1
  /-- Lazy B+-tree insertion counter is at most `2 * P.tableCap 1`. -/
  insCount_le : (v .hdr).readBits (ptrBitsOf P) (ptrBitsOf P) ≤ 2 * P.tableCap 1
  /-- Active quotients in `.quots` lie strictly below `P.quotUniv 1`. -/
  quot_lt : ∀ idx < tc,
    (v .quots).readBits (idx * Nat.clog 2 (P.quotUniv 1)) (Nat.clog 2 (P.quotUniv 1)) <
      P.quotUniv 1
  /-- Active keys in `.keys` are pairwise distinct. -/
  key_inj : ∀ i < tc, ∀ j < tc,
    (v .keys).readBits (i * P.idBits 1) (P.idBits 1) =
      (v .keys).readBits (j * P.idBits 1) (P.idBits 1) → i = j
  /-- SWAR B+-tree slice in `.btree` refines the dense key locator over `[0, tc)`. -/
  slice_valid : ValidRootSlice P ((v .hdr).readBits (ptrBitsOf P) (ptrBitsOf P))
    (extractBTreeSlice (rootBTreeEnv P w 0 0) (rootBTreeNSlice P) ((v .btree).packWords w))
    (fun k => (List.range tc).find? fun idx =>
      (v .keys).readBits (idx * P.idBits 1) (P.idBits 1) == k)
  /-- Root table queries agree with the dense `(key, quot)` prefix and `row`. -/
  query_eq : ∀ k : Fin (2 ^ P.idBits 1),
    (rn.table.query k).map (fun qv => (qv.1.val, qv.2.val)) =
      ((List.range tc).find? fun idx =>
        (v .keys).readBits (idx * P.idBits 1) (P.idBits 1) == k.val).map fun idx =>
        ((v .quots).readBits (idx * Nat.clog 2 (P.quotUniv 1)) (Nat.clog 2 (P.quotUniv 1)),
          row idx)

/-- Recursive `AddressSpaceStore` representation of the subtree rooted at `(l, u)`
(`2 ≤ l ≤ P.depth`). -/
@[expose] def SubtreeRep (P : TreeSchedule) (w : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ P.depth)
    (u : Fin (P.numNodes l)) (v : AddressSpaceStore (SubtreeSlot P l)) : Prop :=
  if hlt : l < P.depth then
    InnerNodeRep P w l (st.inner l h2 hlt u) (fun f => v (.here f)) ∧
      ∀ b : Fin (2 ^ P.branchBits l),
        SubtreeRep P w scheme st (l + 1) (Nat.le_succ_of_le h2) hlt
          (P.childNodeEquiv l (u, b)) (fun s => v (.child hlt b s))
  else
    LeafNodeRep P w scheme
      (st.leaves (Nat.le_antisymm hl (Nat.le_of_not_lt hlt) ▸ u))
      (fun f => v (.here f))
termination_by P.depth - l

/-- Representation of level-1 root `u₁` (with active count `tc` and shared-pool value row `row`)
together with all of its recursive level-2 child subtrees. -/
structure RootSubtreeRep (P : TreeSchedule) (w : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u₁ : Fin (P.numNodes 1)) (tc : ℕ)
    (v : AddressSpaceStore (RootSubtreeSlot P)) (row : ℕ → ℕ) : Prop where
  /-- Level-1 root node representation. -/
  rootNode : RootNodeRep P w (st.roots u₁) tc (fun f => v (.root f)) row
  /-- Recursive representation of every level-2 child subtree. -/
  children : ∀ b : Fin (2 ^ P.branchBits 1),
    SubtreeRep P w scheme st 2 le_rfl P.two_le_depth
      (P.childNodeEquiv 1 (u₁, b)) (fun s => v (.child b s))

/-- Representation of the strict ancestor spine above `(l₀, u₀)` (`2 ≤ l₀ ≤ P.depth`). -/
structure AncSpineRep (P : TreeSchedule) (w : ℕ) (st : P.TreeState)
    (l₀ : ℕ) (h2 : 2 ≤ l₀) (hl : l₀ ≤ P.depth) (u₀ : Fin (P.numNodes l₀))
    (tc : ℕ) (v : AddressSpaceStore (AncSpineSlot l₀)) (row : ℕ → ℕ) : Prop where
  /-- Level-1 root ancestor representation. -/
  rootNode : RootNodeRep P w (st.roots (P.ancestorAt (Nat.one_le_of_lt h2) u₀)) tc
    (fun f => v (.root f)) row
  /-- Every strict inner ancestor at level `2 ≤ j < l₀`. -/
  inner : ∀ (j : ℕ) (h2j : 2 ≤ j) (hlt : j < l₀),
    InnerNodeRep P w j (st.inner j h2j (hlt.trans_le hl) (P.ancestorAt hlt.le u₀))
      (fun f => v (.inner j h2j hlt f))

/-- Representation of every sibling subtree branching off the ancestor spine from level `1` to
`(l₀, u₀)`. -/
@[expose] def OffSpineRep (P : TreeSchedule) (w : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (l₀ : ℕ) (hl : l₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes l₀)) (v : AddressSpaceStore (OffSpineSlot P l₀ u₀)) : Prop :=
  ∀ (j : ℕ) (h1 : 1 ≤ j) (hlt : j < l₀) (b : Fin (2 ^ P.branchBits j))
    (hne : b ≠ P.childBranch j (P.ancestorAt hlt u₀)),
    SubtreeRep P w scheme st (j + 1) (Nat.succ_le_succ h1) (hlt.trans_le hl)
      (P.childNodeEquiv j (P.ancestorAt hlt.le u₀, b))
      (fun s => v ⟨j, h1, hlt, b, hne, s⟩)

/-- Shared read-only-after-init table invariants over `CoreRegion.tabs`, shifted to
`schemeBitOffOf P` so canonical table environments apply directly at `streamBase = 0`. -/
structure StaticTabsRep (P : TreeSchedule) (w : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (tabs : AddressSpace) : Prop where
  /-- Sampled Fisher-Yates leaf permutation scheme. -/
  schemeExtracted :
    extractScheme 0 (schemeBitOffOf P) (schemeElemBitsOf P) w
      (2 ^ P.idBits P.depth) (P.nLow P.depth)
      ((AddressSpace.prependBank (fun _ : Fin (schemeBitOffOf P) => 0) tabs.toBits).packWords w) =
      scheme
  /-- Shared leaf minimap lookup tables (`powK` and `subTab`). -/
  mmTabRep :
    MinimapTablesRep (canonicalMinimapEnv P w 0) (leafX P) scheme
      ((AddressSpace.prependBank (fun _ : Fin (schemeBitOffOf P) => 0) tabs.toBits).packWords w)
  /-- Shared leaf minimap transition and relocation tables. -/
  mmTransRep :
    MinimapTransRep (canonicalMinimapEnv P w 0) (canonicalMinimapReplaceLayout P) scheme
      ((AddressSpace.prependBank (fun _ : Fin (schemeBitOffOf P) => 0) tabs.toBits).packWords w)
  /-- Persistent Pascal binomial table `chooseTab`. -/
  chooseRep :
    ChooseTabRep (canonicalMinimapEnv P w 0) (canonicalMinimapReplaceLayout P) (chooseTabOffOf P)
      ((AddressSpace.prependBank (fun _ : Fin (schemeBitOffOf P) => 0) tabs.toBits).packWords w)
  /-- Precomputed per-level `LevelDesc` table. -/
  descRep :
    LevelDescTableRep P (canonicalLayoutOffsets P) 0 (descBaseOffOf P) (descFieldBits P) w P.cap
      ((AddressSpace.prependBank (fun _ : Fin (schemeBitOffOf P) => 0) tabs.toBits).packWords w)
  /-- Precomputed level-3 DFS lookup table. -/
  dfsTabRep :
    let mm := canonicalMinimapEnv P w 0
    DfsLookupTabRep P
      (mkCanonicalDfsEnv P w 0 0 0 P.cap (descBaseOffOf P) (descFieldBits P) (sub3BaseOffOf P)
        (dfsScratchOffOf P) (dfsTabOffOf P) (leafSubBitsOf P) mm.subTabOff mm.subEntryBits)
      P.cap
      ((AddressSpace.prependBank (fun _ : Fin (schemeBitOffOf P) => 0) tabs.toBits).packWords w)

/-- Zero-based representation of the shared level-1 root value pool over its directory port `dir`
and value-array slice `val`. -/
@[expose] def SharedRootPoolRep {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (dir val : AddressSpace) : Prop :=
  let fe0 := canonicalRootForestEnv h w 0 0
  let dirLen := rootPoolDirFieldsOf fe0 * fe0.ptrBits
  let poolBits := AddressSpace.prependBank (fun i : Fin dirLen => dir.toBits.mem i.val) val.toBits
  RootPoolRep V { rootPoolEnv fe0 with dirBitOff := 0, valPoolBitOff := dirLen }
    cnts vals (poolBits.packWords w)

/-- Full-tree recursive `AddressSpaceStore CoreRegion` representation invariant. -/
structure TreeStoreRep {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (padCard : ℕ)
    (r : AddressSpaceStore CoreRegion) : Prop where
  /-- Value-universe bound ensuring every value fits in a single `w`-bit word. -/
  val_le_two_pow : V ≤ 2 ^ w
  /-- Four-Russians carryless-multiplication table in `CoreRegion.clmul`. -/
  clmulRep : ClmulTabRep 0 (clmulChunkBits (canonicalSchedule h).cap) w ((r .clmul).packWords w)
  /-- Sentinel counter and `1`-bit pad-cardinality flag in `CoreRegion.hdr`. -/
  hdrRep :
    (r .hdr).readBits 0 (sentCountBitsOf (canonicalSchedule h)) = st.sentCount ∧
    padCard ≤ 1 ∧
    (r .hdr).readBits (sentCountBitsOf (canonicalSchedule h)) 1 = padCard
  /-- Shared static tables in `CoreRegion.tabs`. -/
  tabsRep : StaticTabsRep (canonicalSchedule h) w scheme (r .tabs)
  /-- Level-0 top-router hash seed in `topSeedSpan`. -/
  topSeedRep :
    st.topSeed = extractNodeSeed (canonicalSchedule h) 0 0 0 (canonicalSchedule h).cap w
      (((topSeedSpan (canonicalSchedule h)).get r).packWords w)
  /-- Shared root value pool coupled with every recursive level-1 `RootSubtreeRep`. -/
  forest :
    ∃ (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
      SharedRootPoolRep h w cnts vals (r .rootPoolDir) ((rootPoolValSpan h).get r) ∧
      ∀ u₁ : Fin ((canonicalSchedule h).numNodes 1),
        RootSubtreeRep (canonicalSchedule h) w scheme st u₁ (cnts u₁.val)
          ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get r) (vals u₁.val)

/-! ## Section 3: Recursive Subtree Laws and Zipper `focus` -/

/-- `SubtreeRep` depends only on `st`'s inner and leaf nodes inside `P.InSubtree l u`. -/
theorem SubtreeRep.congr_state {P : TreeSchedule} {w : ℕ}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st st' : P.TreeState} {l : ℕ} {h2 : 2 ≤ l} {hl : l ≤ P.depth}
    {u : Fin (P.numNodes l)} {v : AddressSpaceStore (SubtreeSlot P l)}
    (hinner : ∀ (j : ℕ) (h2j : 2 ≤ j) (hlt : j < P.depth) (x : Fin (P.numNodes j)),
      P.InSubtree l u j x → st'.inner j h2j hlt x = st.inner j h2j hlt x)
    (hleaves : ∀ x : Fin (P.numNodes P.depth),
      P.InSubtree l u P.depth x → st'.leaves x = st.leaves x)
    (hr : SubtreeRep P w scheme st l h2 hl u v) :
    SubtreeRep P w scheme st' l h2 hl u v := by
  rw [SubtreeRep] at hr ⊢
  by_cases hlt : l < P.depth
  · rw [dite_eq_left hlt] at hr ⊢
    refine ⟨(hinner l h2 hlt u (P.inSubtree_refl u)).symm ▸ hr.1, fun b => ?_⟩
    exact SubtreeRep.congr_state
      (fun j h2j hltj x hx =>
        hinner j h2j hltj x ((P.inSubtree_step_iff u x).mpr (Or.inr ⟨b, hx⟩)))
      (fun x hx => hleaves x ((P.inSubtree_step_iff u x).mpr (Or.inr ⟨b, hx⟩))) (hr.2 b)
  · rw [dite_eq_right hlt] at hr ⊢
    obtain rfl : l = P.depth := Nat.le_antisymm hl (Nat.le_of_not_lt hlt)
    exact (hleaves u (P.inSubtree_refl u)).symm ▸ hr
termination_by P.depth - l

section Recursive

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Flat `InSubtree` characterization of `SubtreeRep` over `subtreeLayoutWith`. -/
theorem SubtreeRep.iff_forall_inSubtree (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w : ℕ} {seedPort : CoreRegion} (hsp : seedPort = .seeds ∨ seedPort = .altSeeds)
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState}
    (l : ℕ) (h2 : 2 ≤ l) (hl : l ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes l)) (r : AddressSpaceStore CoreRegion) :
    SubtreeRep (canonicalSchedule h) w scheme st l h2 hl u
      ((subtreeLayoutWith h seedPort hsp l h2 hl u).get r) ↔
    (∀ (j : ℕ) (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
        (v : Fin ((canonicalSchedule h).numNodes j)),
      (canonicalSchedule h).InSubtree l u j v →
      InnerNodeRep (canonicalSchedule h) w j (st.inner j h2j hlt v)
        (fun f => (nodeSpanWith h seedPort j v.val f).get r)) ∧
    (∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      (canonicalSchedule h).InSubtree l u (canonicalSchedule h).depth v →
      LeafNodeRep (canonicalSchedule h) w scheme (st.leaves v)
        (fun f => (nodeSpanWith h seedPort (canonicalSchedule h).depth v.val f).get r)) := by
  let P := canonicalSchedule h
  rw [SubtreeRep]
  by_cases hlt : l < P.depth
  · rw [dite_eq_left hlt]
    have ih (b : Fin (2 ^ P.branchBits l)) :=
      SubtreeRep.iff_forall_inSubtree h (w := w) hsp (scheme := scheme) (st := st)
        (l + 1) (Nat.le_succ_of_le h2) hlt (P.childNodeEquiv l (u, b)) r
    refine ⟨fun ⟨hin, hch⟩ => ⟨fun j h2j hltj v hm => ?_, fun v hm => ?_⟩,
      fun ⟨hin, hlf⟩ => ⟨hin l h2 hlt u (P.inSubtree_refl u), fun b => (ih b).mpr
        ⟨fun j h2j hltj v hb =>
          hin j h2j hltj v ((P.inSubtree_step_iff u v).mpr (Or.inr ⟨b, hb⟩)),
         fun v hb => hlf v ((P.inSubtree_step_iff u v).mpr (Or.inr ⟨b, hb⟩))⟩⟩⟩
    · rcases (P.inSubtree_step_iff u v).mp hm with ⟨rfl, rfl⟩ | ⟨b, hb⟩
      · exact hin
      · exact ((ih b).mp (hch b)).1 j h2j hltj v hb
    · rcases (P.inSubtree_step_iff u v).mp hm with ⟨he, _⟩ | ⟨b, hb⟩
      · exact absurd he (Nat.ne_of_lt hlt)
      · exact ((ih b).mp (hch b)).2 v hb
  · rw [dite_eq_right hlt]
    obtain rfl : l = (canonicalSchedule h).depth := Nat.le_antisymm hl (Nat.le_of_not_lt hlt)
    refine ⟨fun hlf => ⟨fun _ _ hltj _ ⟨hle, _⟩ => absurd (hle.trans_lt hltj) (Nat.lt_irrefl _),
      fun v ⟨_, hanc⟩ => ?_⟩, fun ⟨_, hlf⟩ => hlf u (P.inSubtree_refl u)⟩
    rw [P.ancestorAt_refl] at hanc
    subst hanc
    exact hlf
termination_by (canonicalSchedule h).depth - l
decreasing_by exact Nat.sub_lt_sub_left hlt (Nat.lt_succ_self l)

private theorem subRep_cast (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w k : ℕ} {sp : CoreRegion} (hsp : sp = .seeds ∨ sp = .altSeeds)
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {r : AddressSpaceStore CoreRegion}
    (hk2 : 2 ≤ k) (hkl : k ≤ (canonicalSchedule h).depth)
    {x y : Fin ((canonicalSchedule h).numNodes k)} (he : x = y)
    (hs : SubtreeRep (canonicalSchedule h) w scheme st k hk2 hkl x
      ((subtreeLayoutWith h sp hsp k hk2 hkl x).get r)) :
    SubtreeRep (canonicalSchedule h) w scheme st k hk2 hkl y
      ((subtreeLayoutWith h sp hsp k hk2 hkl y).get r) :=
  he ▸ hs

private theorem innerRep_cast (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w j : ℕ} {sp : CoreRegion} {st : (canonicalSchedule h).TreeState}
    {r : AddressSpaceStore CoreRegion} (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    {x y : Fin ((canonicalSchedule h).numNodes j)} (he : x = y)
    (hi : InnerNodeRep (canonicalSchedule h) w j (st.inner j h2 hlt x)
      (fun f => (nodeSpanWith h sp j x.val f).get r)) :
    InnerNodeRep (canonicalSchedule h) w j (st.inner j h2 hlt y)
      (fun f => (nodeSpanWith h sp j y.val f).get r) :=
  he ▸ hi

private theorem rootRep_cast (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w tc : ℕ} {sp : CoreRegion} {st : (canonicalSchedule h).TreeState}
    {r : AddressSpaceStore CoreRegion} {row : ℕ → ℕ}
    {x y : Fin ((canonicalSchedule h).numNodes 1)} (he : x = y)
    (hr : RootNodeRep (canonicalSchedule h) w (st.roots x) tc
      (fun f => (rootSpanWith h sp x.val f).get r) row) :
    RootNodeRep (canonicalSchedule h) w (st.roots y) tc
      (fun f => (rootSpanWith h sp y.val f).get r) row :=
  he ▸ hr

/-- Zipper decomposition of `RootSubtreeRep` at the level-1 ancestor of `(l₀, u₀)`
(`2 ≤ l₀ ≤ depth`) into the target `SubtreeRep`, strict ancestor spine `AncSpineRep`, and
sibling-subtree `OffSpineRep`. -/
theorem RootSubtreeRep.focus (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w : ℕ} {seedPort : CoreRegion} (hsp : seedPort = .seeds ∨ seedPort = .altSeeds)
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState}
    {l₀ : ℕ} (h2 : 2 ≤ l₀) (hl : l₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes l₀))
    (tc : ℕ) (r : AddressSpaceStore CoreRegion) (row : ℕ → ℕ) :
    let P := canonicalSchedule h
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2) u₀
    RootSubtreeRep P w scheme st u₁ tc
      ((rootSubtreeLayoutWith h seedPort hsp u₁).get r) row ↔
    SubtreeRep P w scheme st l₀ h2 hl u₀
      ((subtreeLayoutWith h seedPort hsp l₀ h2 hl u₀).get r) ∧
    AncSpineRep P w st l₀ h2 hl u₀ tc
      ((ancSpineLayoutWith h seedPort hsp l₀ h2 hl u₀).get r) row ∧
    OffSpineRep P w scheme st l₀ hl u₀
      ((offSpineLayoutWith h seedPort hsp l₀ hl u₀).get r) := by
  let P := canonicalSchedule h
  revert hl u₀
  induction l₀, h2 using Nat.le_induction with
  | base =>
    intro hl u₀
    have hself : P.childNodeEquiv 1 (P.ancestorAt (Nat.one_le_of_lt (le_rfl : 2 ≤ 2)) u₀,
        P.childBranch 1 u₀) = u₀ := by
      rw [P.ancestorAt_le_succ, P.childNodeEquiv_parent_branch]
    refine ⟨fun ⟨hrt, hch⟩ => ⟨subRep_cast h hsp le_rfl hl hself (hch (P.childBranch 1 u₀)),
        ⟨hrt, fun _ h2j hlt => absurd (h2j.trans_lt hlt) (Nat.lt_irrefl _)⟩,
        fun j h1 hlt b _ => ?_⟩, fun ⟨hsub, ⟨hrt, _⟩, hoff⟩ => ⟨hrt, fun b => ?_⟩⟩
    · obtain rfl : j = 1 := by omega
      exact hch b
    · rcases eq_or_ne b (P.childBranch 1 u₀) with rfl | hb
      · exact subRep_cast h hsp le_rfl hl hself.symm hsub
      · exact hoff 1 le_rfl Nat.one_lt_two b (by rwa [P.ancestorAt_refl])
  | succ m hm ih =>
    intro hl u₀
    have hml : m < P.depth := hl
    let p := P.parentNode m u₀
    have hu1 : P.ancestorAt (Nat.one_le_of_lt (Nat.le_succ_of_le hm)) u₀ =
        P.ancestorAt (Nat.one_le_of_lt hm) p := P.ancestorAt_succ _ u₀
    have hself := P.childNodeEquiv_parent_branch m u₀
    have hih := ih hml.le p
    dsimp only at hih ⊢
    rw [hu1]
    refine Iff.trans hih ?_
    rw [SubtreeRep, dite_eq_left hml]
    refine ⟨fun ⟨⟨hin, hch⟩, ⟨hrt, hanc⟩, hoff⟩ =>
        ⟨subRep_cast h hsp (Nat.le_succ_of_le hm) hl hself (hch (P.childBranch m u₀)),
         ⟨rootRep_cast h hu1.symm hrt, fun j h2j hlt => ?_⟩, fun j h1 hlt b hne => ?_⟩,
      fun ⟨hsub, ⟨hrt, hanc⟩, hoff⟩ =>
        ⟨⟨innerRep_cast h hm hml (P.ancestorAt_le_succ u₀) (hanc m hm (Nat.lt_succ_self m)),
          fun b => ?_⟩,
         ⟨rootRep_cast h hu1 hrt, fun j h2j hlt => innerRep_cast h h2j (hlt.trans hml)
           (P.ancestorAt_succ hlt.le u₀) (hanc j h2j (Nat.lt_succ_of_lt hlt))⟩,
         fun j h1 hlt b hne => subRep_cast h hsp (Nat.succ_le_succ h1) (hlt.trans_le hml.le)
           (congrArg (fun a => P.childNodeEquiv j (a, b)) (P.ancestorAt_succ hlt.le u₀))
           (hoff j h1 (Nat.lt_succ_of_lt hlt) b (by rwa [P.ancestorAt_succ hlt u₀]))⟩⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hjm | rfl
      · exact innerRep_cast h h2j (hjm.trans hml) (P.ancestorAt_succ hjm.le u₀).symm
          (hanc j h2j hjm)
      · exact innerRep_cast h hm hml (P.ancestorAt_le_succ u₀).symm hin
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hjm | rfl
      · exact subRep_cast h hsp (Nat.succ_le_succ h1) (hjm.trans_le hml.le)
          (congrArg (fun a => P.childNodeEquiv j (a, b)) (P.ancestorAt_succ hjm.le u₀).symm)
          (hoff j h1 hjm b (by rwa [P.ancestorAt_succ hjm u₀] at hne))
      · exact subRep_cast h hsp (Nat.le_succ_of_le hm) hl
          (congrArg (fun a => P.childNodeEquiv _ (a, b)) (P.ancestorAt_le_succ u₀).symm) (hch b)
    · rcases eq_or_ne b (P.childBranch m u₀) with rfl | hb
      · exact subRep_cast h hsp (Nat.le_succ_of_le hm) hl hself.symm hsub
      · exact subRep_cast h hsp (Nat.le_succ_of_le hm) hl
          (congrArg (fun a => P.childNodeEquiv m (a, b)) (P.ancestorAt_le_succ u₀))
          (hoff m (Nat.one_le_of_lt hm) (Nat.lt_succ_self m) b (by rwa [P.ancestorAt_refl]))

/-! ## Section 4: Store-Level Framing Theorems -/

private theorem span_disj_node_fp (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {S : Set NodeSlot} {ℓ u : ℕ}
    (hF : ∀ rg i, i ∈ F.bits rg → rg ∈ nonRepStreamRegions ∨
      ∃ f ∈ S, (nodeSpanWith h .seeds ℓ u f).port = rg ∧
        i ∈ (nodeSpanWith h .seeds ℓ u f).bits)
    {p : BitSpan CoreRegion} (hnr : p.port ∉ nonRepStreamRegions)
    (hd : ∀ f ∈ S, p.port = (nodeSpanWith h .seeds ℓ u f).port →
      Disjoint p.bits (nodeSpanWith h .seeds ℓ u f).bits) :
    Disjoint p.bits (F.bits p.port) :=
  Set.disjoint_left.mpr fun _ hi hiF =>
    (hF p.port _ hiF).elim hnr fun ⟨f, hf, hp, hif⟩ =>
      Set.disjoint_left.mp (hd f hf hp.symm) hi hif

private theorem subtreeRep_of_node_fp (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w ℓ l : ℕ} {F : StoreFootprint CoreRegion} {S : Set NodeSlot}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {r r' : AddressSpaceStore CoreRegion}
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (hl2 : 2 ≤ l) (hld : l ≤ (canonicalSchedule h).depth)
    (c : Fin ((canonicalSchedule h).numNodes l))
    (hmod : ModifiesStore F r r') (hres : ∀ rg, rg ∉ F.resize)
    (hF : ∀ rg i, i ∈ F.bits rg → rg ∈ nonRepStreamRegions ∨
      ∃ f ∈ S, (nodeSpanWith h .seeds ℓ u.val f).port = rg ∧
        i ∈ (nodeSpanWith h .seeds ℓ u.val f).bits)
    (hout : ¬ (canonicalSchedule h).InSubtree l c ℓ u)
    (hs : SubtreeRep (canonicalSchedule h) w scheme st l hl2 hld c
      ((subtreeLayoutWith h .seeds (Or.inl rfl) l hl2 hld c).get r)) :
    SubtreeRep (canonicalSchedule h) w scheme st l hl2 hld c
      ((subtreeLayoutWith h .seeds (Or.inl rfl) l hl2 hld c).get r') := by
  have hce : (subtreeLayoutWith h .seeds (Or.inl rfl) l hl2 hld c).get r' =
      (subtreeLayoutWith h .seeds (Or.inl rfl) l hl2 hld c).get r :=
    BitLayout.get_eq_of_disjoint _ hmod (fun _ => hres _) fun s => by
      have ps := resolve_spec s hld c
      dsimp only [subtreeLayoutWith]
      rcases hr : s.resolve c with ⟨j, v, g⟩
      rw [hr] at ps
      obtain ⟨hj, hjd, hv, hin⟩ := ps
      refine span_disj_node_fp h hF (nodeSpan_port_not_nonRep h j v g) fun f _ hp =>
        nodeSpanWith_disjoint h (Or.inl rfl) (hl2.trans hj) hjd h2 hℓ hv u.isLt (fun he => ?_) hp
      dsimp only at he
      obtain ⟨rfl, he'⟩ := Prod.mk.inj he
      obtain ⟨rfl, -⟩ := Prod.mk.inj he'
      exact hout hin
  rwa [hce]

private theorem node_fp_views_eq (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ : ℕ} {F : StoreFootprint CoreRegion} {S : Set NodeSlot}
    {r r' : AddressSpaceStore CoreRegion}
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (hmod : ModifiesStore F r r') (hres : ∀ rg, rg ∉ F.resize)
    (hF : ∀ rg i, i ∈ F.bits rg → rg ∈ nonRepStreamRegions ∨
      ∃ f ∈ S, (nodeSpanWith h .seeds ℓ u.val f).port = rg ∧
        i ∈ (nodeSpanWith h .seeds ℓ u.val f).bits) :
    (topSeedSpan (canonicalSchedule h)).get r' = (topSeedSpan (canonicalSchedule h)).get r ∧
    (rootPoolValSpan h).get r' = (rootPoolValSpan h).get r ∧
    (ancSpineLayoutWith h .seeds (Or.inl rfl) ℓ h2 hℓ u).get r' =
      (ancSpineLayoutWith h .seeds (Or.inl rfl) ℓ h2 hℓ u).get r ∧
    (offSpineLayoutWith h .seeds (Or.inl rfl) ℓ hℓ u).get r' =
      (offSpineLayoutWith h .seeds (Or.inl rfl) ℓ hℓ u).get r ∧
    (∀ f ∉ S, (nodeSpanWith h .seeds ℓ u.val f).get r' =
      (nodeSpanWith h .seeds ℓ u.val f).get r) := by
  have hnr (rg : CoreRegion) (hr : rg = .seeds ∨ rg = .valStore) : rg ∉ nonRepStreamRegions := by
    rcases hr with rfl | rfl <;>
      simp only [nonRepStreamRegions, Set.mem_ofPred_eq, CoreRegion.toFin] <;> decide
  refine ⟨BitSpan.get_eq_of_disjoint _ hmod (hres _)
      (span_disj_node_fp h hF (hnr .seeds (Or.inl rfl)) fun f _ hp => ?_),
    BitSpan.get_eq_of_disjoint _ hmod (hres _) (span_disj_node_fp h hF (hnr .valStore (Or.inr rfl))
      fun f _ hp => nodeSpan_disj_rootPoolVal h ℓ u.val f hp.symm),
    BitLayout.get_eq_of_disjoint _ hmod (fun _ => hres _) fun k => ?_,
    BitLayout.get_eq_of_disjoint _ hmod (fun _ => hres _) fun k => ?_,
    fun f hf => BitSpan.get_eq_of_disjoint _ hmod (hres _) (span_disj_node_fp h hF
      (nodeSpan_port_not_nonRep h ℓ u.val f) fun g hg hp =>
        nodeSpanWith_disjoint h (Or.inl rfl) h2 hℓ h2 hℓ u.isLt u.isLt
          (fun he => hf ((Prod.mk.inj (Prod.mk.inj he).right).right ▸ hg)) hp)⟩
  · cases f with
    | seed =>
      have hs := seed_slot_disj (canonicalSchedule h) (Nat.zero_le _) hℓ
        ((canonicalSchedule h).numNodes_pos 0) u.isLt (Or.inl (by omega))
      simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mul, Nat.add_zero] at hs
      exact hs
    | wait => cases hp
    | _ =>
      dsimp only [topSeedSpan, nodeSpanWith] at hp
      split_ifs at hp
  · cases k with
    | root fr => exact span_disj_node_fp h hF (rootSpan_port_not_nonRep h _ fr) fun _ _ hp =>
                   rootSpan_disj_nodeSpan h (Or.inl rfl) (Fin.isLt _) h2 hℓ u.isLt hp
    | inner _ h2j hltj fj =>
      exact span_disj_node_fp h hF (nodeSpan_port_not_nonRep h _ _ fj) fun _ _ hp =>
        nodeSpanWith_disjoint h (Or.inl rfl) h2j (hltj.le.trans hℓ) h2 hℓ (Fin.isLt _) u.isLt
          (fun he => Nat.ne_of_lt hltj (Prod.mk.inj he).1) hp
  · refine Set.disjoint_left.mpr fun i hi hiF => (hF _ i hiF).elim (by
      dsimp only [offSpineLayoutWith, subtreeLayoutWith]
      rcases k.slot.resolve ((canonicalSchedule h).childNodeEquiv k.lvl
        ((canonicalSchedule h).ancestorAt k.hlt.le u, k.branch)) with ⟨j, v, g⟩
      exact nodeSpan_port_not_nonRep h j v g) fun ⟨f, _, hp, ⟨ha, hb⟩⟩ => ?_
    exact Set.disjoint_left.mp
      (offSpine_disj_subtree h (Or.inl rfl) h2 hℓ u (StoreFootprint.only Set.univ) k)
      hi ⟨.here f, i - (nodeSpanWith h .seeds ℓ u.val f).off, hp,
        show i - (nodeSpanWith h .seeds ℓ u.val f).off <
          (nodeSpanWith h .seeds ℓ u.val f).len by omega,
        Set.mem_ofPred_eq.mpr (Set.mem_univ _), (Nat.add_sub_of_le ha).symm⟩

private theorem hdr_tabs_of_toBits {P : TreeSchedule} {w padCard sc₁ sc₂ : ℕ}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {h₁ h₂ t₁ t₂ : AddressSpace} (hsc : sc₂ = sc₁)
    (hh : h₂.toBits = h₁.toBits) (ht : t₂.toBits = t₁.toBits)
    (hhr : h₁.readBits 0 (sentCountBitsOf P) = sc₁ ∧ padCard ≤ 1 ∧
      h₁.readBits (sentCountBitsOf P) 1 = padCard)
    (htr : StaticTabsRep P w scheme t₁) :
    (h₂.readBits 0 (sentCountBitsOf P) = sc₂ ∧ padCard ≤ 1 ∧
      h₂.readBits (sentCountBitsOf P) 1 = padCard) ∧
    StaticTabsRep P w scheme t₂ := by
  obtain ⟨a, b, c, d, e, f⟩ := htr
  dsimp only at f
  refine ⟨?_, ?_⟩
  · dsimp only [AddressSpace.readBits]
    rw [hh, hsc]
    exact hhr
  · constructor <;> (try dsimp only) <;> rw [ht] <;> assumption

/-- Preserve `TreeStoreRep` across a `ModifiesStore` transition touching only `nonRepStreamRegions`
and slots `S` of a single node `(ℓ, u)` (`2 ≤ ℓ ≤ depth`), framing the ancestor spine, off-spine
zipper, sibling level-1 subtrees, and child subtrees by exact `BitLayout` equality. -/
theorem TreeStoreRep.of_node_write {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w padCard ℓ : ℕ} {F : StoreFootprint CoreRegion} {S : Set NodeSlot}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {r r' : AddressSpaceStore CoreRegion}
    (hrep : TreeStoreRep h w scheme st padCard r)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (hmod : ModifiesStore F r r') (hres : ∀ rg, rg ∉ F.resize)
    (hF : ∀ rg i, i ∈ F.bits rg → rg ∈ nonRepStreamRegions ∨
      ∃ f ∈ S, (nodeSpanWith h .seeds ℓ u.val f).port = rg ∧
        i ∈ (nodeSpanWith h .seeds ℓ u.val f).bits)
    (hcl : ClmulTabRep 0 (clmulChunkBits (canonicalSchedule h).cap) w ((r' .clmul).packWords w))
    (htop : st'.topSeed = st.topSeed) (hsc : st'.sentCount = st.sentCount)
    (hroots : st'.roots = st.roots)
    (hinner_ne : ∀ (j : ℕ) (h2j : 2 ≤ j) (hltj : j < (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (∀ he : j = ℓ, he ▸ v ≠ u) → st'.inner j h2j hltj v = st.inner j h2j hltj v)
    (hleaves_ne : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      (∀ he : (canonicalSchedule h).depth = ℓ, he ▸ v ≠ u) → st'.leaves v = st.leaves v)
    (hself_in : ∀ hlt : ℓ < (canonicalSchedule h).depth,
      InnerNodeRep (canonicalSchedule h) w ℓ (st.inner ℓ h2 hlt u)
        (fun f => (nodeSpanWith h .seeds ℓ u.val f).get r) →
      (∀ f ∉ S, (nodeSpanWith h .seeds ℓ u.val f).get r' =
        (nodeSpanWith h .seeds ℓ u.val f).get r) →
      InnerNodeRep (canonicalSchedule h) w ℓ (st'.inner ℓ h2 hlt u)
        (fun f => (nodeSpanWith h .seeds ℓ u.val f).get r'))
    (hself_lf : ∀ heq : ℓ = (canonicalSchedule h).depth,
      LeafNodeRep (canonicalSchedule h) w scheme (st.leaves (heq ▸ u))
        (fun f => (nodeSpanWith h .seeds ℓ u.val f).get r) →
      (∀ f ∉ S, (nodeSpanWith h .seeds ℓ u.val f).get r' =
        (nodeSpanWith h .seeds ℓ u.val f).get r) →
      LeafNodeRep (canonicalSchedule h) w scheme (st'.leaves (heq ▸ u))
        (fun f => (nodeSpanWith h .seeds ℓ u.val f).get r')) :
    TreeStoreRep h w scheme st' padCard r' := by
  let P := canonicalSchedule h
  have hport (rg : CoreRegion) (h1 : rg = .hdr ∨ rg = .tabs ∨ rg = .rootPoolDir) :=
    hmod.toBits_eq (hres rg) fun _ hi => (hF rg _ hi).elim
      (by rcases h1 with rfl | rfl | rfl <;>
            simp only [nonRepStreamRegions, Set.mem_ofPred_eq, CoreRegion.toFin] <;> decide)
      (fun ⟨f, _, hp, _⟩ => nodeSpan_port_ne_shared h ℓ u.val f
        (h1.imp_right fun h' => h'.imp_right Or.inr) hp)
  have hsub_st {l : ℕ} {hl2 : 2 ≤ l} {hld : l ≤ P.depth} {c : Fin (P.numNodes l)}
      {v : AddressSpaceStore (SubtreeSlot P l)} (hout : ¬ P.InSubtree l c ℓ u)
      (hs : SubtreeRep P w scheme st l hl2 hld c v) : SubtreeRep P w scheme st' l hl2 hld c v :=
    hs.congr_state
      (fun j h2j hltj x hx => hinner_ne j h2j hltj x (by rintro rfl hv
                                                         exact hout (hv ▸ hx)))
      (fun x hx => hleaves_ne x (by rintro rfl hv
                                    exact hout (hv ▸ hx)))
  obtain ⟨htop_eq, hpv_eq, hanc_eq, hoff_eq, hkeep⟩ := node_fp_views_eq h h2 hℓ u hmod hres hF
  obtain ⟨cnts, vals, hpool, hfor⟩ := hrep.forest
  obtain ⟨hhdr, htabs⟩ := hdr_tabs_of_toBits hsc (hport .hdr (Or.inl rfl))
    (hport .tabs (Or.inr (Or.inl rfl))) hrep.hdrRep hrep.tabsRep
  refine ⟨hrep.val_le_two_pow, hcl, hhdr, htabs, htop.trans (htop_eq.symm ▸ hrep.topSeedRep),
    cnts, vals, ?_, fun u₁ => ?_⟩
  · simp only [SharedRootPoolRep, hport .rootPoolDir (Or.inr (Or.inr rfl)), hpv_eq]
    exact hpool
  rcases eq_or_ne u₁ (P.ancestorAt (Nat.one_le_of_lt h2) u) with rfl | hu1
  · obtain ⟨hsub, hanc, hoff⟩ := (RootSubtreeRep.focus h (Or.inl rfl) h2 hℓ u _ r _).mp (hfor _)
    refine (RootSubtreeRep.focus h (Or.inl rfl) h2 hℓ u _ r' _).mpr ⟨?_, ?_, ?_⟩
    · rw [SubtreeRep] at hsub ⊢
      by_cases hlt : ℓ < P.depth
      · rw [dite_eq_left hlt] at hsub ⊢
        refine ⟨hself_in hlt hsub.1 hkeep, fun b => ?_⟩
        exact hsub_st (fun ⟨hle, _⟩ => Nat.not_succ_le_self ℓ hle)
          (subtreeRep_of_node_fp h h2 hℓ u (Nat.le_succ_of_le h2) hlt _
            hmod hres hF (fun ⟨hle, _⟩ => Nat.not_succ_le_self ℓ hle) (hsub.2 b))
      · rw [dite_eq_right hlt] at hsub ⊢
        exact hself_lf (Nat.le_antisymm hℓ (Nat.le_of_not_lt hlt)) hsub hkeep
    · rw [hanc_eq]
      exact ⟨hroots.symm ▸ hanc.rootNode, fun j h2j hltj =>
        (hinner_ne j h2j (hltj.trans_le hℓ) _ fun he => (Nat.ne_of_lt hltj he).elim).symm ▸
          hanc.inner j h2j hltj⟩
    · rw [hoff_eq]
      intro j h1 hltj b hne
      refine hsub_st (fun ⟨_, ha⟩ => hne ?_) (hoff j h1 hltj b hne)
      have hcb := congrArg (P.childBranch j) ha.symm
      rwa [P.childBranch_childNodeEquiv] at hcb
  · have hrt_eq : (fun f => (rootSpanWith h .seeds u₁.val f).get r') =
        fun f => (rootSpanWith h .seeds u₁.val f).get r := funext fun fr =>
      BitSpan.get_eq_of_disjoint _ hmod (hres _) (span_disj_node_fp h hF
        (rootSpan_port_not_nonRep h u₁.val fr) fun _ _ hp =>
          rootSpan_disj_nodeSpan h (Or.inl rfl) u₁.isLt h2 hℓ u.isLt hp)
    refine ⟨?_, fun b => ?_⟩
    · change RootNodeRep P w (st'.roots u₁) _ (fun f => (rootSpanWith h .seeds u₁.val f).get r') _
      rw [hroots, hrt_eq]
      exact (hfor u₁).rootNode
    · have hout : ¬ P.InSubtree 2 (P.childNodeEquiv 1 (u₁, b)) ℓ u := fun ⟨_, ha⟩ => hu1 <| by
        have hp := congrArg (P.parentNode 1) ha.symm
        rwa [P.parentNode_childNodeEquiv, ← P.ancestorAt_le_succ, P.ancestorAt_trans] at hp
      exact hsub_st hout (subtreeRep_of_node_fp h h2 hℓ u le_rfl P.two_le_depth _
        hmod hres hF hout ((hfor u₁).children b))

/-- Preserve `TreeStoreRep` across a `ModifiesStore` transition touching only `nonRepStreamRegions`,
`rootMeta`, `rootPoolDir`, and `rootPoolValSpan h`, replacing the shared root pool and level-1
root nodes while keeping every level-2 child `SubtreeRep` by exact `BitLayout` equality. -/
theorem TreeStoreRep.of_rootForest_write {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w padCard : ℕ} {F : StoreFootprint CoreRegion}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {r r' : AddressSpaceStore CoreRegion}
    (hrep : TreeStoreRep h w scheme st padCard r)
    (hmod : ModifiesStore F r r') (hres : ∀ rg, rg ∉ F.resize)
    (hF : ∀ rg i, i ∈ F.bits rg → rg ∈ nonRepStreamRegions ∨ rg = .rootMeta ∨ rg = .rootPoolDir ∨
      (rg = .valStore ∧ i ∈ (rootPoolValSpan h).bits))
    (hcl : ClmulTabRep 0 (clmulChunkBits (canonicalSchedule h).cap) w ((r' .clmul).packWords w))
    (htop : st'.topSeed = st.topSeed) (hsc : st'.sentCount = st.sentCount)
    (hinner : st'.inner = st.inner) (hleaves : st'.leaves = st.leaves)
    (hroots' : (∀ u₁ : Fin ((canonicalSchedule h).numNodes 1),
        (st.roots u₁).seed = extractNodeSeed (canonicalSchedule h) 1 0 0
          (canonicalSchedule h).cap w
          (((rootSpanWith h .seeds u₁.val .seed).get r').packWords w)) →
      ∃ (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
        SharedRootPoolRep h w cnts vals (r' .rootPoolDir) ((rootPoolValSpan h).get r') ∧
        ∀ u₁ : Fin ((canonicalSchedule h).numNodes 1),
          RootNodeRep (canonicalSchedule h) w (st'.roots u₁) (cnts u₁.val)
            (fun f => (rootSpanWith h .seeds u₁.val f).get r') (vals u₁.val)) :
    TreeStoreRep h w scheme st' padCard r' := by
  let P := canonicalSchedule h
  have hport (rg : CoreRegion) (h1 : rg = .hdr ∨ rg = .tabs ∨ rg = .seeds) :=
    hmod.toBits_eq (hres rg) fun _ hi => by
      rcases h1 with rfl | rfl | rfl <;>
        rcases hF _ _ hi with hnr | hc | hc | ⟨hc, _⟩ <;>
        first
        | cases hc
        | (simp only [nonRepStreamRegions, Set.mem_ofPred_eq, CoreRegion.toFin] at hnr
           exact absurd hnr (by decide))
  have hsd := hport .seeds (Or.inr (Or.inr rfl))
  obtain ⟨_, _, -, hfor⟩ := hrep.forest
  obtain ⟨hhdr, htabs⟩ := hdr_tabs_of_toBits hsc (hport .hdr (Or.inl rfl))
    (hport .tabs (Or.inr (Or.inl rfl))) hrep.hdrRep hrep.tabsRep
  obtain ⟨cnts', vals', hpool', hrn'⟩ := hroots' fun u₁ => by
    dsimp only [BitSpan.get, rootSpanWith]
    rw [hsd]
    exact (hfor u₁).rootNode.seed_eq
  refine ⟨hrep.val_le_two_pow, hcl, hhdr, htabs, ?_, cnts', vals', hpool',
    fun u₁ => ⟨hrn' u₁, fun b => ?_⟩⟩
  · dsimp only [BitSpan.get, topSeedSpan]
    rw [htop, hsd]
    exact hrep.topSeedRep
  · let L := subtreeLayoutWith h .seeds (Or.inl rfl) 2 le_rfl P.two_le_depth
      (P.childNodeEquiv 1 (u₁, b))
    have hce : L.get r' = L.get r :=
      BitLayout.get_eq_of_disjoint L hmod (fun _ => hres _) fun s =>
        Set.disjoint_left.mpr fun i hi hiF => by
          dsimp only [L, subtreeLayoutWith] at hi hiF
          rcases hr : s.resolve (P.childNodeEquiv 1 (u₁, b)) with ⟨j, v, f⟩
          rw [hr] at hi hiF
          rcases hF _ i hiF with hnr | hc | hc | ⟨hc, hpv⟩
          · exact nodeSpan_port_not_nonRep h j v f hnr
          · exact nodeSpan_port_ne_shared h j v f (Or.inr (Or.inr (Or.inl rfl))) hc
          · exact nodeSpan_port_ne_shared h j v f (Or.inr (Or.inr (Or.inr rfl))) hc
          · exact Set.disjoint_left.mp (nodeSpan_disj_rootPoolVal h j v f hc) hpv hi
    have hch : SubtreeRep P w scheme st 2 le_rfl P.two_le_depth
        (P.childNodeEquiv 1 (u₁, b)) (L.get r) := (hfor u₁).children b
    rw [← hce] at hch
    exact hch.congr_state (fun _ _ _ _ _ => hinner ▸ rfl) (fun _ _ => hleaves ▸ rfl)

end Recursive

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace

end
