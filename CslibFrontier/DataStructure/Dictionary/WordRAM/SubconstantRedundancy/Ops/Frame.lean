/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Canonical Region Bounds, Width Bounds, and Depth-4 Regime Witness

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5). Provides the shared canonical region-ordering chain, tight bitstream slice bounds,
canonical seed, level-3 DFS, and leaf spillover-header word-width bounds under `U ≤ 2 ^ w`, and
the closed depth-`≥ 4` `ValidRegime` existence witness `exists_validRegime_four_le_depth`.
Flat `TreeMemRep` and `rootForestPot` framing lives in `SubtreeSpace`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.RegionOrder`:
  adjacent canonical bitstream region-ordering inequalities from `mmLookupEndOff` through
  `layoutTotalBits h`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_seed_widths_le_w`:
  canonical `clmulChunkBits`, `branchBits`, and double-tabulation character-width bounds `≤ w`
  under `U ≤ 2 ^ w`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_nodeInner_bounds`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_waitLevel_bounds`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_leafSub_bounds`:
  shared canonical bit-offset bounds for inner-node metadata/payload slices, waiting-list slices,
  and split leaf sub-index slices.
* `Ops.canonical_leafSpillHdrBits_le_w`:
  canonical leaf spillover-header width bound `≤ w` under `U ≤ 2 ^ w`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_region_order`:
  establishes `RegionOrder h` for any `ValidRegime`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.innerPayload_end_le`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.innerPayload_bounds_canonical`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.waitSlice_end_le`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.waitSlice_bounds_canonical`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.innerMeta_bounds`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.leaf_hdr_bounds`:
  tight canonical bit-offset bounds for inner-node payload and metadata slices, waiting-list
  slices, and split leaf headers.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.level_slot_end_le`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.sub3NodeOff_eq`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_sub3_width_bounds`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.sub3_node_bounds`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.leafSub_eq_ge3`:
  cumulative level-slot end bound, left-associated `Layout.sub3NodeOff` expansion, level-3 DFS
  subtree node-entry width and containment bounds, and the `3 ≤ depth` `leafSubBitOff`
  decomposition into `Layout.sub3NodeOff`.
* `Ops.exists_validRegime_four_le_depth`:
  closed `ValidRegime` existence witness with `1 ≤ L` and `4 ≤ depth`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

open Cslib.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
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
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.Probability
open Cslib.Tactic

private theorem sum_range_add_le (f : ℕ → ℕ) {ℓ N : ℕ} (h : ℓ < N) :
    (∑ j ∈ Finset.range ℓ, f j) + f ℓ ≤ ∑ j ∈ Finset.range N, f j :=
  Finset.sum_range_succ f ℓ ▸ Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- Slot `u < count` of stride `s` inside level `ℓ < N` (with `f ℓ = count * s`) ends at or before
the cumulative prefix offset of level `N`. -/
theorem level_slot_end_le (f : ℕ → ℕ) {b ℓ N u count s : ℕ}
    (hℓN : ℓ < N) (hu : u < count) (hf : f ℓ = count * s) :
    b + (∑ j ∈ Finset.range ℓ, f j) + u * s + s ≤ b + ∑ j ∈ Finset.range N, f j := by
  have hsum := sum_range_add_le f hℓN
  rw [hf] at hsum
  have hm := StrideOmega.mul_add_le_of_lt (s := s) hu
  omega

/-- Canonical word-width bounds for seed-extractor chunk, branch, and double-tabulation character
widths under `U ≤ 2 ^ w`. -/
theorem canonical_seed_widths_le_w {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    let P := canonicalSchedule h
    clmulChunkBits P.cap ≤ w ∧
    ∀ ℓ < P.depth, P.branchBits ℓ ≤ w ∧
      (P.usesDoubleTabRouter ℓ →
        FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
          (P.routerRightUniv ℓ) ≤ w) := by
  intro P
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have hn_lt : n < 2 ^ w := by omega
  have hL_lt : Nat.log 2 n < w :=
    (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hn_lt
  have hcb := clmulChunkBits_le n
  have hL4 := h.four_le_log
  rw [max_eq_left hn2, max_eq_right (by omega : 1 ≤ Nat.log 2 n / 3)] at hcb
  have hcl_w : clmulChunkBits P.cap ≤ w := by
    rw [canonicalSchedule_cap h]
    omega
  have hnn_le (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) : P.numNodes ℓ ≤ n :=
    (P.numNodes_le_cap hℓ).trans_eq (canonicalSchedule_cap h)
  refine ⟨hcl_w, fun ℓ hlt => ⟨?_, fun hdt => ?_⟩⟩
  · have h2pow : 2 ^ P.branchBits ℓ ≤ n :=
      (P.numNodes_succ ℓ ▸ Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)).trans (hnn_le (ℓ + 1) hlt)
    exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (h2pow.trans_lt hn_lt)).le
  · obtain ⟨_, hcd1, hcd_le, _⟩ := DfsCoordSpec.routerSeedBits_dt_bounds P hdt
    have hnf : P.nFloor ℓ ≤ n :=
      (Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)).trans
        ((P.numNodes_mul_nFloor_le_cap hlt.le).trans_eq (canonicalSchedule_cap h))
    have h2b := ((Nat.le_mul_of_pos_left _ hcd1).trans hcd_le).trans
      ((Nat.le_self_pow two_ne_zero _).trans (routerSeedBits_sq_le_nFloor h hlt))
    exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (h2b.trans_lt (hnf.trans_lt hn_lt))).le

/-! ## Section 1: Canonical Region Ordering and Tight Slice Bounds -/

/-- Adjacent canonical bitstream region-ordering inequalities for `canonicalSchedule h`, from the
end of the minimap lookup tables through `layoutTotalBits h`. -/
structure RegionOrder {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : Prop where
  /-- Minimap lookup tables end at or before the alternate-seed region. -/
  lkp_alt : mmLookupEndOff (canonicalMinimapEnv (canonicalSchedule h) 0 0) ≤
    altSeedRegionOffOf (canonicalSchedule h)
  /-- Alternate-seed region starts at or before the waiting-list region. -/
  alt_w : altSeedRegionOffOf (canonicalSchedule h) ≤ waitRegionOffOf (canonicalSchedule h)
  /-- Waiting-list region starts at or before the inner-metadata region. -/
  w_m : waitRegionOffOf (canonicalSchedule h) ≤ metaRegionOffOf (canonicalSchedule h)
  /-- Inner-metadata region starts at or before the level-3 DFS subtree region. -/
  m_s3 : metaRegionOffOf (canonicalSchedule h) ≤ sub3BaseOffOf (canonicalSchedule h)
  /-- Level-3 DFS subtree region starts at or before the depth-2 leaf sub-index region. -/
  s3_l2 : sub3BaseOffOf (canonicalSchedule h) ≤ leafSub2BaseOffOf (canonicalSchedule h)
  /-- Depth-2 leaf sub-index region starts at or before the leaf spillover-header region. -/
  l2_lsh : leafSub2BaseOffOf (canonicalSchedule h) ≤ leafSpillHdrBaseOffOf (canonicalSchedule h)
  /-- Leaf spillover-header region starts strictly before the staged-header workspace. -/
  lsh_lt_wth : leafSpillHdrBaseOffOf (canonicalSchedule h) < workTmpHdrOffOf (canonicalSchedule h)
  /-- Staged-header workspace slot ends strictly before the level-1 root forest. -/
  wth_fbo : workTmpHdrOffOf (canonicalSchedule h) + leafHdrBits (canonicalSchedule h) <
    forestBitOffOf (canonicalSchedule h)
  /-- Level-1 root forest starts at or before the inner-node payload region. -/
  fbo_pay : forestBitOffOf (canonicalSchedule h) ≤ payloadBaseOffOf h
  /-- Inner-node payload region starts at or before the leaf spillover-slot region. -/
  pay_sl : payloadBaseOffOf h ≤ leafSlotsBaseOffOf h
  /-- Leaf spillover-slot region starts strictly before `layoutTotalBits h`. -/
  sl_lt_tb : leafSlotsBaseOffOf h < layoutTotalBits h

/-- Canonical bitstream regions satisfy `RegionOrder h` for every `ValidRegime`. -/
theorem canonical_region_order {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : RegionOrder h := by
  let P := canonicalSchedule h
  have hsd : seedRegionOffOf P ≤ altSeedRegionOffOf P := Nat.le_add_right _ _
  have hds : dfsScratchOffOf P ≤ altSeedRegionOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hsd)
  have hel : elemTabOffOf P ≤ altSeedRegionOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hds)))
  have hch : chooseTabOffOf P ≤ altSeedRegionOffOf P := (Nat.le_add_right _ _).trans hel
  have hlkp : mmLookupEndOff (canonicalMinimapEnv P 0 0) ≤ altSeedRegionOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hch))
  have hsp_pos : 0 < P.numNodes P.depth * leafSpillHdrBitsOf P :=
    Nat.mul_pos (P.numNodes_pos _) (le_max_left 1 _)
  have hlw : leafSpillHdrBaseOffOf P < workTmpHdrOffOf P := by
    dsimp only [workTmpHdrOffOf]
    omega
  have hst : leafSlotsBaseOffOf h < layoutTotalBits h := by
    dsimp only [layoutTotalBits]
    omega
  exact ⟨hlkp, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, hlw,
    workTmpHdrOffOf_add_leafHdrBits_lt_forestBitOffOf P, Nat.le_add_right _ _,
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), hst⟩

/-- Canonical inner-node payload slice for `(ℓ, u)` (`2 ≤ ℓ < depth`) ends at or before the
cumulative payload start offset of any strictly later level `N > ℓ`. -/
theorem innerPayload_end_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w streamBase : ℕ) {ℓ N : ℕ}
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth) (hℓN : ℓ < N)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let ie := nodeInnerTableEnv h w streamBase ℓ u.val
    ie.payloadBitOff + innerPayloadBits ie ≤
      payloadBaseOffOf h + cumPayloadQuotBitsOf P N +
        cumPayloadSlotsOf P N * Nat.clog 2 P.valBound := by
  intro P ie
  have hq : cumPayloadQuotBitsOf P ℓ +
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 (P.quotUniv ℓ) ≤ cumPayloadQuotBitsOf P N := by
    simpa only [cumPayloadQuotBitsOf, P, ite_eq_left (And.intro h2 hlt)] using
      sum_range_add_le (fun j => if 2 ≤ j ∧ j < P.depth then
        P.numNodes j * P.tableCap j * Nat.clog 2 (P.quotUniv j) else 0) hℓN
  have hs0 : cumPayloadSlotsOf P ℓ + P.numNodes ℓ * P.tableCap ℓ ≤ cumPayloadSlotsOf P N := by
    simpa only [cumPayloadSlotsOf, P, ite_eq_left (And.intro h2 hlt)] using
      sum_range_add_le (fun j => if 2 ≤ j ∧ j < P.depth then
        P.numNodes j * P.tableCap j else 0) hℓN
  have hs : cumPayloadSlotsOf P ℓ * Nat.clog 2 P.valBound +
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 P.valBound ≤
      cumPayloadSlotsOf P N * Nat.clog 2 P.valBound :=
    (Nat.add_mul _ _ _).symm.le.trans (Nat.mul_le_mul_right (Nat.clog 2 P.valBound) hs0)
  have hu : u.val * (P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound)) +
      P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound) ≤
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 (P.quotUniv ℓ) +
        P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 P.valBound :=
    (StrideOmega.mul_add_le_of_lt u.isLt).trans_eq
      (by rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc])
  dsimp only [ie, nodeInnerTableEnv, innerPayloadBits, innerSlotBits, P] at hq hs hu ⊢
  omega

/-- Canonical inner-node payload slice for `(ℓ, u)` (`2 ≤ ℓ < depth`) lies inside
`[payloadBaseOffOf h, leafSlotsBaseOffOf h)`. -/
theorem innerPayload_bounds_canonical {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w streamBase ℓ : ℕ)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let ie := nodeInnerTableEnv h w streamBase ℓ u.val
    payloadBaseOffOf h ≤ ie.payloadBitOff ∧
    ie.payloadBitOff + innerPayloadBits ie ≤ leafSlotsBaseOffOf h :=
  ⟨(Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    innerPayload_end_le h w streamBase h2 hlt hlt u⟩

/-- Canonical waiting-list slice for `(ℓ, u)` (`2 ≤ ℓ ≤ depth`) ends at or before
`waitBaseOffOf P N` for any strictly later level `N > ℓ`. -/
theorem waitSlice_end_le (P : TreeSchedule) (w streamBase : ℕ) {ℓ N : ℕ}
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (hℓN : ℓ < N) (u : Fin (P.numNodes ℓ)) :
    (nodeWaitEnv P w streamBase ℓ u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv P w streamBase ℓ u.val) ≤ waitBaseOffOf P N :=
  level_slot_end_le (levelWaitSliceBits P) hℓN u.isLt (ite_eq_left ⟨h2, hℓ⟩)

/-- Canonical waiting-list slice for `(ℓ, u)` (`2 ≤ ℓ ≤ depth`) lies inside
`[waitRegionOffOf P, metaRegionOffOf P)`. -/
theorem waitSlice_bounds_canonical (P : TreeSchedule) (w streamBase ℓ : ℕ)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    let we := nodeWaitEnv P w streamBase ℓ u.val
    waitRegionOffOf P ≤ we.waitBitOff ∧
    we.waitBitOff + waitSliceBits we ≤ metaRegionOffOf P :=
  ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
    waitSlice_end_le P w streamBase h2 hℓ (Nat.lt_succ_of_le hℓ) u⟩

/-- When `3 ≤ P.depth`, level-3 subtree slice `u₃` ends at or before `leafSub2BaseOffOf P`. -/
private theorem sub3_slice_end_le (P : TreeSchedule) (h3 : 3 ≤ P.depth)
    (u₃ : Fin (P.numNodes 3)) :
    sub3BaseOffOf P + u₃.val * sub3TotalBits P (leafSubBitsOf P) +
      sub3TotalBits P (leafSubBitsOf P) ≤ leafSub2BaseOffOf P := by
  have hu := StrideOmega.mul_add_le_of_lt (s := sub3TotalBits P (leafSubBitsOf P)) u₃.isLt
  have hreg : sub3RegionBitsOf P = P.numNodes 3 * sub3TotalBits P (leafSubBitsOf P) :=
    ite_eq_left h3
  dsimp only [leafSub2BaseOffOf]
  omega

/-- Left-associated expansion of `sub3NodeOff` matching `sub3SubtreeMatches_of_slice`. -/
theorem sub3NodeOff_eq (P : TreeSchedule) (u₃ j v_rel : ℕ) :
    sub3NodeOff P u₃ j v_rel = sub3BaseOffOf P + u₃ * sub3TotalBits P (leafSubBitsOf P) +
      sub3RelOff P (leafSubBitsOf P) j + v_rel * sub3NodeBits P (leafSubBitsOf P) j := by
  simp only [sub3NodeOff, sub3RelNodeOff, Nat.add_assoc]

/-- Canonical word-width bounds for level-3 DFS subtree entries: whenever `U ≤ 2 ^ w` and
`3 ≤ depth`, both `sub3TotalBits P (leafSubBitsOf P)` and `P.idBits 3 + 4` fit within `w` bits. -/
theorem canonical_sub3_width_bounds {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (h3 : 3 ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    sub3TotalBits P (leafSubBitsOf P) ≤ w ∧ P.idBits 3 + 4 ≤ w := by
  intro P
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hL_w : Nat.log 2 n ≤ w := (Nat.log_lt_of_lt_pow (by omega) (by omega)).le
  have hL300 : 300 ≤ Nat.log 2 n := h.three_hundred_le_log_log.trans (Nat.log_le_self 2 _)
  have hs3 := canonical_sub3TotalBits_add_idBits3_le h h3
  dsimp only [P]
  omega

/-- For any node `(ℓ, u)` at level `3 ≤ ℓ ≤ P.depth`, its `sub3` node-entry width fits within
`sub3TotalBits P (leafSubBitsOf P)` and its slice at `sub3NodeOff` lies inside
`[sub3BaseOffOf P, leafSub2BaseOffOf P)`. -/
theorem sub3_node_bounds (P : TreeSchedule) {ℓ : ℕ}
    (h3 : 3 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    let cb := cumBranchFrom P 3 ℓ
    let off := sub3NodeOff P (u.val / 2 ^ cb) ℓ (u.val % 2 ^ cb)
    sub3NodeBits P (leafSubBitsOf P) ℓ ≤ sub3TotalBits P (leafSubBitsOf P) ∧
    sub3BaseOffOf P ≤ off ∧
    off + sub3NodeBits P (leafSubBitsOf P) ℓ ≤ leafSub2BaseOffOf P := by
  intro cb off
  have hdiv : u.val / 2 ^ cb < P.numNodes 3 :=
    Nat.div_lt_of_lt_mul (n := 2 ^ cb) (lt_of_lt_of_eq u.isLt
      ((numNodes_eq_mul_two_pow_cumBranchFrom P h3).trans (Nat.mul_comm _ _)))
  have hrel := sub3RelOff_add_node_le_total P (leafSubBitsOf P) h3 hℓ
    (Nat.mod_lt u.val (Nat.two_pow_pos cb))
  have hsl := sub3_slice_end_le P (h3.trans hℓ) ⟨u.val / 2 ^ cb, hdiv⟩
  dsimp only [off, sub3NodeOff, sub3RelNodeOff, cb] at hrel hsl ⊢
  omega

/-- Canonical inner-node metadata slice for `(ℓ, u)` (`2 ≤ ℓ < depth`) lies inside
`[metaRegionOffOf P, leafSub2BaseOffOf P)` (in `[metaRegionOffOf P, sub3BaseOffOf P)` when `ℓ = 2`,
and in `[sub3BaseOffOf P, leafSub2BaseOffOf P)` when `3 ≤ ℓ`). -/
theorem innerMeta_bounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w streamBase : ℕ) {ℓ : ℕ}
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let ie := nodeInnerTableEnv h w streamBase ℓ u.val
    metaRegionOffOf P ≤ ie.metaBitOff ∧
    ie.metaBitOff + innerMetaBits ie ≤ leafSub2BaseOffOf P := by
  let P := canonicalSchedule h
  dsimp only [nodeInnerTableEnv, innerMetaBits]
  by_cases hlt3 : ℓ < 3
  · rw [ite_eq_left hlt3]
    have hhi : metaBaseOffOf P ℓ + u.val * nodeInnerMetaBits P ℓ + nodeInnerMetaBits P ℓ ≤
        sub3BaseOffOf P :=
      level_slot_end_le (levelInnerMetaSliceBits P) hlt u.isLt (ite_eq_left ⟨by omega, hlt⟩)
    exact ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
      hhi.trans (Nat.le_add_right _ _)⟩
  · have h3 : 3 ≤ ℓ := Nat.le_of_not_lt hlt3
    rw [ite_eq_right hlt3]
    obtain ⟨-, hlo, hhi⟩ := sub3_node_bounds P h3 hlt.le u
    have hsn : sub3NodeBits P (leafSubBitsOf P) ℓ =
        P.nodeHashSeedBits ℓ + P.tableCap ℓ * (P.idBits ℓ + 4) :=
      congrArg (P.nodeHashSeedBits ℓ + ·) (ite_eq_left hlt)
    have hms : metaRegionOffOf P ≤ sub3BaseOffOf P := Nat.le_add_right _ _
    dsimp only [P] at hlo hhi hsn hms ⊢
    omega

/-- When `3 ≤ P.depth`, `leafSubBitOff` for canonical leaf `u` lands right after its seed inside
`sub3NodeOff`, with leaf stride `nodeHashSeedBits + leafSubBitsOf` and in-range level-3 ancestor. -/
theorem leafSub_eq_ge3 {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h3 : 3 ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let cb := cumBranchFrom P 3 P.depth
    leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val =
      sub3NodeOff P (u.val / 2 ^ cb) P.depth (u.val % 2 ^ cb) + P.nodeHashSeedBits P.depth ∧
    sub3NodeBits P (leafSubBitsOf P) P.depth =
      P.nodeHashSeedBits P.depth + leafSubBitsOf P ∧
    u.val / 2 ^ cb < P.numNodes 3 := by
  intro P cb
  have hns : P.nodeHashSeedBits P.depth =
      FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth) := by
    dsimp only [TreeSchedule.nodeHashSeedBits]
    rw [ite_eq_right (Nat.ne_of_gt (lt_of_lt_of_le (by decide) h3)),
      ite_eq_right (Nat.lt_irrefl _), Nat.zero_add]
  have hsn : sub3NodeBits P (leafSubBitsOf P) P.depth =
      P.nodeHashSeedBits P.depth + leafSubBitsOf P :=
    congrArg (P.nodeHashSeedBits P.depth + ·) (ite_eq_right (Nat.lt_irrefl _))
  refine ⟨?_, hsn, ?_⟩
  · dsimp only [leafSubBitOff, TreeLayout.leafStageEnv, canonicalTreeLayout,
      canonicalMinimapReplaceLayout, mkCanonicalDfsEnv, cb, cumBranchFrom, P] at hns hsn ⊢
    rw [sub3NodeOff_eq, ite_eq_right (Nat.not_lt.mpr h3), ite_eq_left h3,
      Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, hsn, hns]
  · exact Nat.div_lt_of_lt_mul (n := 2 ^ cb) (lt_of_lt_of_eq u.isLt
      ((numNodes_eq_mul_two_pow_cumBranchFrom P h3).trans (Nat.mul_comm _ _)))

/-- Canonical split-leaf header bounds for leaf `u` across both `depth < 3` and `3 ≤ depth`: the
sub-index slice lies inside `[sub3BaseOffOf P, leafSpillHdrBaseOffOf P)` and the spillover-header
slice ends at or before `workTmpHdrOffOf P`. -/
theorem leaf_hdr_bounds {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let ls := (canonicalTreeLayout h w base).leafStageEnv
    sub3BaseOffOf P ≤ leafSubBitOff ls u.val ∧
    leafSubBitOff ls u.val + leafSubBitsOf P ≤ leafSpillHdrBaseOffOf P ∧
    leafSpillHdrBitOff ls u.val + leafSpillHdrBitsOf P ≤ workTmpHdrOffOf P := by
  intro P ls
  have r := canonical_region_order h
  have hsp : leafSpillHdrBitOff ls u.val + leafSpillHdrBitsOf P ≤ workTmpHdrOffOf P :=
    (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt u.isLt) _)
  by_cases h3 : 3 ≤ (canonicalSchedule h).depth
  · obtain ⟨hsub_eq, hsn_d, hdiv⟩ := leafSub_eq_ge3 (w := w) (base := base) h h3 u
    have hrel := sub3RelOff_add_node_le_total P (leafSubBitsOf P) h3 le_rfl
      (Nat.mod_lt u.val (Nat.two_pow_pos (cumBranchFrom P 3 P.depth)))
    have hsl := sub3_slice_end_le P h3 ⟨_, hdiv⟩
    have hl2 := r.l2_lsh
    dsimp only [sub3NodeOff, sub3RelNodeOff, ls, P] at hsub_eq hsn_d hrel hsl ⊢
    exact ⟨by omega, by omega, hsp⟩
  · have hm := StrideOmega.mul_add_le_of_lt (s := leafSubBitsOf P) u.isLt
    have hs2 := r.s3_l2
    dsimp only [ls, leafSubBitOff, TreeLayout.leafStageEnv, canonicalTreeLayout,
      canonicalMinimapReplaceLayout, mkCanonicalDfsEnv, leafSpillHdrBaseOffOf,
      leafSub2BitsOf, P] at hm hsp ⊢
    simp only [ite_eq_left (Nat.lt_of_not_ge h3)] at hsp ⊢
    exact ⟨by omega, by omega, hsp⟩

/-- Canonical bit-offset bounds for inner node `(ℓ, u)` (`2 ≤ ℓ < depth`): metadata ends strictly
before `workTmpHdrOffOf`, and payload lies in `[forestBitOffOf, layoutTotalBits)` strictly before
`layoutTotalBits h`. -/
theorem canonical_nodeInner_bounds {U V n R p_min q_min p_max q_max w streamBase ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let env := nodeInnerTableEnv h w streamBase ℓ u.val
    env.metaBitOff + innerMetaBits env < workTmpHdrOffOf P ∧
    forestBitOffOf P ≤ env.payloadBitOff ∧
    env.payloadBitOff + innerPayloadBits env < layoutTotalBits h := by
  have r := canonical_region_order h
  obtain ⟨_, hm_hi⟩ := innerMeta_bounds h w streamBase h2 hlt u
  obtain ⟨hp_lo, hp_hi⟩ := innerPayload_bounds_canonical h w streamBase ℓ h2 hlt u
  exact ⟨(hm_hi.trans r.l2_lsh).trans_lt r.lsh_lt_wth,
    r.fbo_pay.trans hp_lo, hp_hi.trans_lt r.sl_lt_tb⟩

/-- Canonical bit-offset bounds for waiting-list level `ℓ` and node `u` (`2 ≤ ℓ ≤ depth`): both
the node slice and the full level slice end strictly before `workTmpHdrOffOf`. -/
theorem canonical_waitLevel_bounds {U V n R p_min q_min p_max q_max w streamBase ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    (nodeWaitEnv P w streamBase ℓ u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv P w streamBase ℓ u.val) < workTmpHdrOffOf P ∧
    waitBaseOffOf P ℓ + P.numNodes ℓ * nodeWaitSliceBits P ℓ < workTmpHdrOffOf P := by
  intro P
  have r := canonical_region_order h
  have hm_lt : metaRegionOffOf P < workTmpHdrOffOf P :=
    (r.m_s3.trans (r.s3_l2.trans r.l2_lsh)).trans_lt r.lsh_lt_wth
  have hsub := sum_range_add_le (levelWaitSliceBits P) (Nat.lt_add_one_of_le hℓ)
  rw [levelWaitSliceBits, ite_eq_left ⟨h2, hℓ⟩] at hsub
  refine ⟨(waitSlice_bounds_canonical P w streamBase ℓ h2 hℓ u).2.trans_lt hm_lt, ?_⟩
  dsimp only [waitBaseOffOf, metaRegionOffOf, P] at hsub hm_lt ⊢
  omega

/-- Canonical leaf sub-index bit slice for leaf `u` ends within `[0, workTmpHdrOffOf)` across both
`depth < 3` and `3 ≤ depth` layouts. -/
theorem canonical_leafSub_bounds {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    leafSubBitOff tl.leafStageEnv u.val + tl.mmRep.subBits ≤ workTmpHdrOffOf P := by
  obtain ⟨_, hhi, _⟩ := leaf_hdr_bounds (w := w) (base := base) h u
  exact hhi.trans (canonical_region_order h).lsh_lt_wth.le

/-- Canonical leaf spillover-header width fits within `w` bits under `U ≤ 2 ^ w`. -/
theorem canonical_leafSpillHdrBits_le_w {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    leafSpillHdrBitsOf (canonicalSchedule h) ≤ w := by
  have hv := canonicalMinimapEnv_valid h hU 0
  have hcu_pos : 1 ≤ leafChooseUn (canonicalSchedule h) := Nat.choose_pos hv.nLeaf_le_uLeaf
  have hsp_le : leafSpillHdrBitsOf (canonicalSchedule h) ≤ leafHdrBits (canonicalSchedule h) :=
    max_le_max le_rfl (Nat.clog_mono_right _ (Nat.le_mul_of_pos_left _ hcu_pos))
  exact hsp_le.trans hv.hdrBits_le_w

/-! ## Section 2: Closed Depth-4 Regime Witness -/

private theorem witnessBase_23 : 23 ≤ thresholdLogN 1 1 :=
  (by decide : 23 ≤ 2 ^ 5).trans ((Nat.pow_le_pow_right Nat.two_pos (by decide : 5 ≤ 250)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 50)).trans (two_pow_300_le_thresholdLogN 1 1)))

private def witnessLogN : ℕ := 2 ^ thresholdN 1 1

private theorem witnessRegime :
    ValidRegime (2 ^ (2 * witnessLogN)) 2 (2 ^ witnessLogN) (2 ^ witnessLogN) 1 1 1 1 := by
  have hlog : thresholdLogN 1 1 ≤ witnessLogN :=
    ((Nat.lt_two_pow_self (n := thresholdLogN 1 1)).le.trans_eq
      (thresholdN_eq 1 1).symm).trans Nat.lt_two_pow_self.le
  have hU : (2 ^ witnessLogN) ^ (1 + 1) = (2 ^ (2 * witnessLogN)) ^ 1 := by
    rw [show 1 + 1 = 2 from rfl, ← Nat.pow_mul, Nat.mul_comm witnessLogN 2, pow_one]
  refine ⟨le_rfl, le_rfl, le_rfl, by decide, Nat.pow_le_pow_right Nat.two_pos hlog,
    hU.le, hU.symm.le, Nat.two_pow_pos _, le_rfl, ?_⟩
  rw [Nat.log_pow Nat.one_lt_two]
  exact Nat.le_mul_of_pos_right _ Nat.one_le_two_pow

private theorem witnessBaseRegime :
    ValidRegime (thresholdN 1 1 ^ 2) 2 (thresholdN 1 1) (thresholdN 1 1) 1 1 1 1 :=
  ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, by rw [pow_one], by rw [pow_one],
    (thresholdN_eq 1 1).symm ▸ Nat.two_pow_pos _, le_rfl, by
      rw [thresholdN_eq, Nat.log_pow Nat.one_lt_two]
      exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide) witnessBase_23)⟩

private theorem witnessRegime_depth : 4 ≤ (canonicalSchedule witnessRegime).depth := by
  have h23 := witnessBase_23
  have hlog2 : Nat.log 2 (Nat.log 2 (thresholdN 1 1)) = Nat.log 2 (thresholdLogN 1 1) := by
    rw [thresholdN_eq 1 1, Nat.log_pow Nat.one_lt_two]
  have ht300 : 300 ≤ Nat.log 2 (thresholdLogN 1 1) :=
    witnessBaseRegime.three_hundred_le_log_log.trans_eq hlog2
  have h2ls : 2 ^ Nat.logStar (2 ^ witnessLogN) ≤ 128 * (Nat.log 2 (thresholdLogN 1 1) + 1) := by
    have hls1 : Nat.logStar (2 ^ witnessLogN) = Nat.logStar witnessLogN + 1 :=
      (Nat.logStar_of_two_le witnessRegime.two_le_n).trans
        (congrArg (· + 1) (congrArg Nat.logStar (Nat.clog_pow _ _ Nat.one_lt_two)))
    have hls2 : Nat.logStar witnessLogN = Nat.logStar (thresholdN 1 1) + 1 := by
      have hn0_pos : 1 ≤ thresholdN 1 1 := Nat.one_le_two_pow.trans_eq (thresholdN_eq 1 1).symm
      exact (Nat.logStar_of_two_le (Nat.pow_le_pow_right Nat.two_pos hn0_pos)).trans
        (congrArg (· + 1) (congrArg Nat.logStar (Nat.clog_pow _ _ Nat.one_lt_two)))
    have hb := witnessBaseRegime.two_pow_logStar_le_log_log
    rw [hls1, hls2, Nat.pow_add, Nat.pow_add]
    omega
  have htK : 2 ^ 11 * (Nat.log 2 (thresholdLogN 1 1) - 11) ≤ thresholdLogN 1 1 :=
    (Nat.mul_le_mul_left (2 ^ 11) Nat.lt_two_pow_self.le).trans
      ((Nat.pow_add 2 11 _).symm.le.trans
        ((Nat.pow_le_pow_right Nat.two_pos (by omega)).trans (Nat.pow_log_le_self 2 (by omega))))
  rw [show 2 ^ 11 = 2048 from by decide] at htK
  let M := max minRedundancyRatio (2 ^ Nat.logStar (2 ^ witnessLogN))
  let r := redundancyRatio (2 ^ witnessLogN) (2 ^ witnessLogN)
  have hM_pos : 0 < M := (Nat.two_pow_pos _).trans_le (le_max_right _ _)
  have hM_le : M ≤ 128 * (Nat.log 2 (thresholdLogN 1 1) + 1) := by
    dsimp only [M, minRedundancyRatio]
    omega
  have hM_le_n : M ≤ 2 ^ witnessLogN :=
    (by omega : M ≤ thresholdLogN 1 1).trans
      (((Nat.lt_two_pow_self (n := thresholdLogN 1 1)).le.trans_eq (thresholdN_eq 1 1).symm).trans
        ((Nat.lt_two_pow_self (n := thresholdN 1 1)).le.trans
          (Nat.lt_two_pow_self (n := witnessLogN)).le))
  have hdiv_pos : 1 ≤ (2 ^ witnessLogN) / M :=
    (Nat.le_div_iff_mul_le hM_pos).mpr ((one_mul M).symm ▸ hM_le_n)
  have hr_le : r ≤ 2 * M := by
    dsimp only [r, redundancyRatio, effRedundancy]
    rw [max_eq_right hdiv_pos, min_eq_right (Nat.div_le_self _ _), max_eq_left hdiv_pos]
    refine Nat.div_le_of_le_mul ((Nat.lt_mul_div_succ _ (b := M) hM_pos).le.trans ?_)
    have hmul := Nat.mul_le_mul_left M
      (by omega : (2 ^ witnessLogN) / M + 1 ≤ 2 * ((2 ^ witnessLogN) / M))
    rw [Nat.mul_left_comm M 2, ← Nat.mul_assoc, Nat.mul_comm (2 * M)] at hmul
    exact hmul
  have hit3 : Nat.iterLog 3 (2 ^ witnessLogN) = thresholdLogN 1 1 := by
    rw [Nat.iterLog_succ, Nat.iterLog_succ, Nat.iterLog_succ, Nat.iterLog_zero,
      Nat.log_pow Nat.one_lt_two, witnessLogN, Nat.log_pow Nat.one_lt_two,
      thresholdN_eq 1 1, Nat.log_pow Nat.one_lt_two]
  by_contra hlt
  rw [canonicalSchedule_depth] at hlt
  change ¬ 4 ≤ treeDepth (2 ^ (2 * witnessLogN)) r at hlt
  have hle := hit3.symm.le.trans ((Nat.iterLog_mono 3 (Nat.pow_le_pow_right Nat.two_pos
    (Nat.le_mul_of_pos_left witnessLogN Nat.two_pos))).trans ((Nat.iterLog_anti_left _
    (by omega : treeDepth (2 ^ (2 * witnessLogN)) r ≤ 3)).trans
    (iterLog_treeDepth_le witnessRegime.one_le_redundancyRatio)))
  dsimp only [r] at hr_le
  omega

/-- Closed existence witness of a `ValidRegime` with `U = 2 ^ (2 * L)`, `V = 2`, and
`n = R = 2 ^ L` (`1 ≤ L`) whose canonical schedule satisfies `4 ≤ depth`, for non-vacuity checks
over inner levels `3 ≤ ℓ < depth`. -/
theorem exists_validRegime_four_le_depth :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1),
      1 ≤ L ∧ 4 ≤ (canonicalSchedule h).depth :=
  ⟨witnessLogN, witnessRegime, Nat.one_le_two_pow, witnessRegime_depth⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
