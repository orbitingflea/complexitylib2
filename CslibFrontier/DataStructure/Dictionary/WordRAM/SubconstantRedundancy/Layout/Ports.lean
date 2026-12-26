/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Pack
public import CslibFrontier.Computability.WordRAM.AddressSpace.ToFlat
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecSteps
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.BitView
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Regions
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query

/-!
# Seven-Port Physical Address-Space Layout and Flat Lowering

Original formalization infrastructure for the subconstant-redundancy dynamic dictionary
([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5). Packages the canonical dictionary block of
`Layout.Schedule`, `Layout.Space`, and `Layout.Regions` into seven physical address-space ports
(`PhysPort`) packed with a `6`-word runtime length header (`Fin 6 ⊕ Unit`) at an arbitrary flat
base offset `base` via `AddressSpace.packWithHeaderAt` and `AddressSpace.Code.toFlat`:

1. **Read-only configuration port (`cfg`, `cfgWords = 36` words)**: all `36` slots are assigned:
   `U - 1` and `V - 1` in slots `0..1` (so every slot fits in `w` bits under weak `U ≤ 2 ^ w` and
   `V ≤ 2 ^ w`, including `U = V = 2 ^ w`), the `14` fields of `(canonicalTreeLayout h w 0).fe` in
   slots `2..15` (with `w` at slot `2`), the `10` static slot-decode fields in slots `16..25`, the
   `7` Pass-2 workspace bit offsets in slots `26..32`, and the `3` appended `coreRadixBases` words
   in slots `33..35` (slots `2..32` supply the `31` static Pass-2 layout fields, while slots
   `0..1` and `33..35` record the universe bounds and radix-scratch bases for other phases).
2. **Core port (`core`, `coreWords h w` words)**: keeps the canonical `base = 0` block
   `[0, totalSpaceWords h w)` intact (with `CoreRegion.hdr` at bitstream bit `0` and `clmul`
   unchanged), and appends three word-aligned key-only `RadixScratchBases` blocks
   (`keys`, `tmpKeys`, `cnt`) sized for level `1` and `workMaxSubtreeItems P`.
   `coreRadixBases_valid` proves `RadixScratchValid` (including `disj_block`) for every
   `1 ≤ j ≤ depth` and `lenR ≤ workMaxSubtreeItems P`.
3. **Five dedicated global-rehash bridge ports** (`rootPref`, `bridgeSeed`, `overflowCnt`,
   `overflowSlots`, `rKeys`): sized to match the five corresponding workspace slices of
   `Layout.Schedule`, keeping global-rehash bridge state physically disjoint from `core`'s
   `bucketCnt`, `rootOverflowCnt`, `rootOverflowSlots`, and `rKeys` slots when subtree rebuilds
   reuse those slots for `next`, `prev`, the external ancestor-slot table, and `done`.
4. **Space and word-fit bounds**: the eight extra `packedWords` blocks sum to at most
   `forestBitOffOf P - workTmpHdrOffOf P ≤ 20 * R` bits, yielding
   `fullSpaceWords h w ≤ (infoBits U V n + (layoutSpaceConst + 28) * R + w - 1) / w + 74` for all
   `w` and `V` (`74 = 6` header `+ 36` `cfg` `+ 8` from `totalSpaceWords_le` `+ 9` radix rounding
   `+ 15` bridge rounding; at `w = 0`, Lean's `x / 0 = 0` convention gives `64 ≤ 74`), and
   `fullSpaceWords h w < 5 * n * w` plus `Fits w (fullSpaceWords h w)` whenever `U ≤ 2 ^ w` and
   `V ≤ 2 ^ w`.
5. **Two-port-to-flat compiler (`compileCoreToFlat`)**: computable lowering of any `coreSig`
   program (`cfg` read-only, `core` fixed read-write) via `Code.mapPort` into the seven-port
   `Sum.elim` signature, `packWithHeaderAt` (at most `26 + 3 * T` steps), and `Code.toFlat`,
   preserving `¬ReadsWidth`, `[0, base)`, the `6`-word header, `Modifies (Finset.range L)`, `cfg`,
   all five bridge ports, and every flat register outside `Set.range (rg.rm ∘ rg.pack.slot)`.

## Main definitions

* `PhysPort`, `PhysPort.toPack`: the seven physical ports and their indexing into `Fin 6 ⊕ Unit`
  (six fixed prefix ports plus `rKeys` as the tail port).
* `CorePort`, `coreSig`: the two-port view (`cfg` read-only, `core` fixed read-write) used by
  subtree-local operations.
* `cfgWords`, `coreRadixBases`, `coreWords`, `physPortWords`, `physPrefixLens`, `fullSpaceWords`,
  `packOffset_physPrefixLens`: configuration length (`36`), appended radix-sort scratch bases,
  per-port word counts, six-entry prefix-length vector, total packed word footprint including the
  `6`-word header, and definitional expansion of `packOffset (physPrefixLens h w) 6`.
* `canonicalCfgWord`, `CfgRep`: canonical `36`-word configuration table (at `base = 0` inside
  `core`, with `U - 1` and `V - 1` in slots `0..1`) and its port representation predicate.
* `decodePhysStore`: slice projection from flat memory `[0, L)` at runtime base `base` to
  `AddressSpaceStore PhysPort`.
* `CoreFlatRegs`, `compileCoreToFlat`: packed-to-flat register layout and computable lowering from
  `AddressSpace.Code coreSig` to flat `Cslib.WordRAM.Code`.

## Main results

* `physPrefixLens_le_fullSpaceWords`: per-prefix-port upper bound against `fullSpaceWords h w`.
* `coreRadixBases_valid`: `RadixScratchValid` (including `disj_block`) for `coreRadixBases h w` at
  every `1 ≤ j ≤ depth`, `lenR ≤ workMaxSubtreeItems P`, and `coreWords h w ≤ frontier`.
* `fullSpaceWords_le`, `fits_fullSpaceWords`: succinct word-footprint bound for all `w, V`, and
  `fullSpaceWords h w < 5 * n * w` with `Fits w (fullSpaceWords h w)` for `U ≤ 2 ^ w, V ≤ 2 ^ w`.
* `canonicalCfgWord_fits`: every slot of `canonicalCfgWord h w` fits in `w` bits under
  `U ≤ 2 ^ w` and `V ≤ 2 ^ w` (including `U = V = 2 ^ w`).
* `exists_pack_decodePhysStore`: packing round-trip for `decodePhysStore` at any runtime offset
  `base`, `w`-fitting prefix `pre : Fin base → ℕ`, trailing memory `rest`, and bounded
  width-`w` seven-port store with canonical frontiers `physPortWords h w`.
* `compileCoreToFlat_not_readsWidth`, `compileCoreToFlat_execBounded`: CPU-width-blindness
  (`¬ReadsWidth`) preservation and at-most-`26 + 3 * T`-step flat `ExecBounded w L` soundness with
  `[0, base)`, header, `Finset.range L`, `cfg`, and five-bridge-port framing.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

open Cslib.WordRAM
open Cslib.WordRAM.AddressSpace
  (CodeExecPeak HasPackHeaderAt PackRegs embedFlat embedFlat_regs_apply embedFlat_regs_of_notMem
    embedPeak_apply_notMem hasPackHeader_packBank packBank packBank_frontier packDecodeAt
    packOffset packWithHeaderAt packWithHeaderAt_execPeak packWithHeaderAt_not_readsWidth
    prependBank prependMem prependMem_add prependMem_lt slice_packBank_prefix slice_packBank_tail)
open Cslib.WordRAM.RegisterReduce (exactAdditive)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM (RadixSortEnv)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
  (RootForestEnvValid rootForest_subterms_lt_pow)
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

/-! ## Section 1: Port Indices and Capability Signatures -/

/-- The seven physical address-space ports of the packed dictionary layout. -/
inductive PhysPort where
  /-- Read-only `36`-word configuration table (storing `U - 1`, `V - 1`, and `base = 0` fields). -/
  | cfg
  /-- Canonical `[0, totalSpaceWords h w)` block followed by three `RadixScratchBases` arrays. -/
  | core
  /-- Dedicated global-rehash root-bucket prefix-sum port. -/
  | rootPref
  /-- Dedicated global-rehash temporary bridge-router seed port. -/
  | bridgeSeed
  /-- Dedicated global-rehash per-root-bucket overflow-count port. -/
  | overflowCnt
  /-- Dedicated global-rehash root overflow-slot port. -/
  | overflowSlots
  /-- Dedicated global-rehash root-key port (placed as the packed tail slice). -/
  | rKeys
  deriving DecidableEq, Repr

/-- Index the seven `PhysPort`s into `Fin 6 ⊕ Unit` for `k = 6` packing (no unused slot). -/
@[expose] def PhysPort.toPack : PhysPort → Fin 6 ⊕ Unit
  | .cfg => .inl 0 | .core => .inl 1 | .rootPref => .inl 2 | .bridgeSeed => .inl 3
  | .overflowCnt => .inl 4 | .overflowSlots => .inl 5 | .rKeys => .inr ()

/-- Two-port index type for operations that read `cfg` and touch only `core`. -/
inductive CorePort where
  /-- Read-only configuration port. -/
  | cfg
  /-- Fixed-size read-write core dictionary and radix-scratch port. -/
  | core
  deriving DecidableEq, Repr

/-- Capability signature exposing `cfg` as read-only and `core` as fixed read-write. -/
@[expose] def coreSig : AddressSpaceSig CorePort
  | .cfg => .readOnly
  | .core => .readWrite .fixed

private def physPrefixSig : AddressSpaceSig (Fin 6)
  | ⟨0, _⟩ => .readOnly
  | _ => .readWrite .fixed

private def flatHostSig : AddressSpaceSig Unit := fun () => .readWrite .fixed

private def coreToPack : CorePort → Fin 6 ⊕ Unit
  | .cfg => .inl 0
  | .core => .inl 1

private theorem physPrefixSig_le_fixed :
    ∀ j : Fin 6, physPrefixSig j ≤ .readWrite .fixed := by decide

private theorem coreSig_le_packed (p : CorePort) :
    coreSig p ≤ Sum.elim physPrefixSig flatHostSig (coreToPack p) := by
  cases p <;> exact le_rfl

private theorem coreToPack_inj : Function.Injective coreToPack := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-! ## Section 2: Port Sizes, Appended Radix Scratch, and Space Bounds -/

/-- Word length of the read-only `cfg` port (`36`, all `36` slots assigned: `0..1` universe bounds,
`2..32` static Pass-2 layout fields, and `33..35` appended radix-scratch bases). -/
@[expose] def cfgWords : ℕ := 36

section Layout

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Three word-aligned key-only radix-sort scratch bases placed immediately after
`totalSpaceWords h w` inside `PhysPort.core`, sized for level `1` and `workMaxSubtreeItems P`. -/
@[expose] def coreRadixBases (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    RadixScratchBases :=
  let P := canonicalSchedule h
  let sp := totalSpaceWords h w
  let kw := packedWords (workMaxSubtreeItems P) (P.idBits 1) w
  ⟨sp, sp + kw, sp + kw + kw⟩

/-- Total word length of `PhysPort.core`: `totalSpaceWords h w` plus the three appended
`coreRadixBases` arrays (`keys`, `tmpKeys`, and `cnt`). -/
@[expose] def coreWords (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : ℕ :=
  let P := canonicalSchedule h
  let kw := packedWords (workMaxSubtreeItems P) (P.idBits 1) w
  totalSpaceWords h w + kw + kw + packedWords (2 ^ maxRadBitsOf P) (ptrBitsOf P) w

/-- Canonical word length of each of the seven physical ports. -/
@[expose] def physPortWords (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    PhysPort → ℕ :=
  let P := canonicalSchedule h
  fun
  | .cfg => cfgWords
  | .core => coreWords h w
  | .rootPref => packedWords (P.numNodes 1 + 1) (ptrBitsOf P) w
  | .bridgeSeed => packedWords (bridgeSeedBitsOf P) 1 w
  | .overflowCnt => packedWords (P.numNodes 1) (ptrBitsOf P) w
  | .overflowSlots =>
    packedWords (P.numNodes 1 * (2 * P.delta 1)) (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) w
  | .rKeys => packedWords (P.numNodes 1) (2 * descFieldBits P + 1) w

/-- Six-entry prefix-length vector stored in the `packWithHeaderAt` header at `[base, base + 6)`. -/
@[expose] def physPrefixLens (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    Fin 6 → ℕ
  | ⟨0, _⟩ => physPortWords h w .cfg
  | ⟨1, _⟩ => physPortWords h w .core
  | ⟨2, _⟩ => physPortWords h w .rootPref
  | ⟨3, _⟩ => physPortWords h w .bridgeSeed
  | ⟨4, _⟩ => physPortWords h w .overflowCnt
  | ⟨5, _⟩ => physPortWords h w .overflowSlots

/-- Total packed word footprint of the `6`-word header and all seven physical ports. -/
@[expose] def fullSpaceWords (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : ℕ :=
  packOffset (physPrefixLens h w) 6 + physPortWords h w .rKeys

/-- Expand `packOffset (physPrefixLens h w) 6` into the `6`-word header plus the six prefix port
lengths. -/
theorem packOffset_physPrefixLens (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    packOffset (physPrefixLens h w) 6 =
      6 + physPrefixLens h w ⟨0, by decide⟩ + physPrefixLens h w ⟨1, by decide⟩ +
      physPrefixLens h w ⟨2, by decide⟩ + physPrefixLens h w ⟨3, by decide⟩ +
      physPrefixLens h w ⟨4, by decide⟩ + physPrefixLens h w ⟨5, by decide⟩ := rfl

/-- Every prefix port length is bounded by `fullSpaceWords h w`. -/
theorem physPrefixLens_le_fullSpaceWords
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) (i : Fin 6) :
    physPrefixLens h w i ≤ fullSpaceWords h w := by
  have h6 := packOffset_physPrefixLens h w
  have hpo : packOffset (physPrefixLens h w) 6 ≤ fullSpaceWords h w := Nat.le_add_right _ _
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => omega

/-- The appended `coreRadixBases h w` satisfy `RadixScratchValid` (including pairwise disjointness
and `disj_block` against `[0, totalSpaceWords h w)`) at every level `1 ≤ j ≤ depth` and slice
length `lenR ≤ workMaxSubtreeItems P`. -/
theorem coreRadixBases_valid {w j lenR frontier : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hj1 : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hlen : lenR ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hfr : coreWords h w ≤ frontier) :
    RadixScratchValid h w 0 j lenR frontier (coreRadixBases h w) := by
  let P := canonicalSchedule h
  have hid : P.idBits j ≤ P.idBits 1 := Ops.idBits_anti_of_le P le_rfl hj1 hjd
  have hkw : packedWords lenR (P.idBits j) w ≤
      packedWords (workMaxSubtreeItems P) (P.idBits 1) w := packedWords_mono hlen hid
  have hcw : packedWords (2 ^ ((P.idBits j + 3) / 4)) (ptrBitsOf P) w ≤
      packedWords (2 ^ maxRadBitsOf P) (ptrBitsOf P) w :=
    packedWords_mono (Nat.pow_le_pow_right Nat.two_pos (by
      dsimp only [maxRadBitsOf]
      omega)) le_rfl
  have hico {a b c d : ℕ} (hle : b ≤ c) : Disjoint (Set.Ico a b) (Set.Ico c d) :=
    Set.Ico_disjoint_Ico.mpr ((min_le_left _ _).trans (hle.trans (le_max_right _ _)))
  have hwk (a : ℕ) (ha : a ∈ (canonicalRadixSortEnv P w j lenR
      (coreRadixBases h w)).workReg) : totalSpaceWords h w ≤ a ∧ a < coreWords h w := by
    simp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg,
      canonicalRadixSortEnv, coreRadixBases, coreWords, Nat.lt_irrefl, ite_false,
      Set.union_empty, Set.mem_union, Set.mem_Ico] at ha ⊢
    dsimp only [P] at ha hkw hcw
    omega
  refine ⟨fun a ha => (hwk a ha).2.trans_le hfr, ?_,
    Set.disjoint_left.mpr fun a h1 h2 =>
      Nat.not_lt_of_ge (hwk a h1).1 (h2.2.trans_eq (Nat.zero_add _))⟩
  dsimp only [RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg, RadixSortEnv.cntReg,
    RadixSortEnv.reg, canonicalRadixSortEnv, coreRadixBases]
  dsimp only [P] at hkw
  refine List.Pairwise.cons (fun _ hm => ?_)
    (List.Pairwise.cons (fun _ hm => ?_) (List.pairwise_singleton _ _))
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact hico (by omega)
    · rw [List.mem_singleton.mp hm]
      exact hico (by omega)
  · rw [List.mem_singleton.mp hm]
    exact hico (by omega)

/-- Succinct word-footprint bound for the full seven-port packed layout across all `ValidRegime`,
all `w`, and all `V` (at `w = 0`, Lean's `x / 0 = 0` convention reduces this to `64 ≤ 74`). -/
theorem fullSpaceWords_le {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max) :
    fullSpaceWords h w ≤
      (infoBits U V n + (layoutSpaceConst + 28) * R + w - 1) / w + 74 := by
  let P := canonicalSchedule h
  have step {X B C N k : ℕ} (hx : X ≤ (B + w - 1) / w + C) :
      X + packedWords N k w ≤ (B + N * k + w - 1) / w + (C + 3) :=
    (Nat.add_le_add_right hx _).trans (div_add_packedWords_le B C N k w)
  have h1 := step (N := workMaxSubtreeItems P) (k := P.idBits 1) (totalSpaceWords_le (w := w) h)
  have h2 := step (N := workMaxSubtreeItems P) (k := P.idBits 1) h1
  have h3 := step (N := 2 ^ maxRadBitsOf P) (k := ptrBitsOf P) h2
  have h4 := step (N := P.numNodes 1 + 1) (k := ptrBitsOf P) h3
  have h5 := step (N := bridgeSeedBitsOf P) (k := 1) h4
  have h6 := step (N := P.numNodes 1) (k := ptrBitsOf P) h5
  have h7 := step (N := P.numNodes 1 * (2 * P.delta 1))
    (k := P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) h6
  have h8 := step (N := P.numNodes 1) (k := 2 * descFieldBits P + 1) h7
  have hwk_R : forestBitOffOf P - workTmpHdrOffOf P ≤ 20 * R :=
    (le_two_mul_effRedundancy_of_mul_ratio_le h.redundancy_pos h.one_le_redundancyRatio
      (workRegion_slack_le h)).trans (Nat.mul_le_mul_left 20 (effRedundancy_le n R))
  have hkey : workMaxSubtreeItems P * P.idBits 1 ≤
      workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hextra :
      workMaxSubtreeItems P * P.idBits 1 + workMaxSubtreeItems P * P.idBits 1 +
      2 ^ maxRadBitsOf P * ptrBitsOf P + (P.numNodes 1 + 1) * ptrBitsOf P +
      bridgeSeedBitsOf P * 1 + P.numNodes 1 * ptrBitsOf P +
      P.numNodes 1 * (2 * P.delta 1) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) +
      P.numNodes 1 * (2 * descFieldBits P + 1) ≤ forestBitOffOf P - workTmpHdrOffOf P := by
    dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
      workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
      workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf,
      workPathOffOf]
    omega
  have hdiv :
      (infoBits U V n + (layoutSpaceConst + 8) * R +
        workMaxSubtreeItems P * P.idBits 1 + workMaxSubtreeItems P * P.idBits 1 +
        2 ^ maxRadBitsOf P * ptrBitsOf P + (P.numNodes 1 + 1) * ptrBitsOf P +
        bridgeSeedBitsOf P * 1 + P.numNodes 1 * ptrBitsOf P +
        P.numNodes 1 * (2 * P.delta 1) * (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) +
        P.numNodes 1 * (2 * descFieldBits P + 1) + w - 1) / w ≤
      (infoBits U V n + (layoutSpaceConst + 28) * R + w - 1) / w :=
    Nat.div_le_div_right (by
      have hR : (layoutSpaceConst + 28) * R = (layoutSpaceConst + 8) * R + 20 * R :=
        Nat.add_mul (layoutSpaceConst + 8) 20 R
      omega)
  have hfull : fullSpaceWords h w = 42 +
      (totalSpaceWords h w + packedWords (workMaxSubtreeItems P) (P.idBits 1) w +
        packedWords (workMaxSubtreeItems P) (P.idBits 1) w +
        packedWords (2 ^ maxRadBitsOf P) (ptrBitsOf P) w +
        packedWords (P.numNodes 1 + 1) (ptrBitsOf P) w +
        packedWords (bridgeSeedBitsOf P) 1 w +
        packedWords (P.numNodes 1) (ptrBitsOf P) w +
        packedWords (P.numNodes 1 * (2 * P.delta 1))
          (P.idBits 1 + Nat.clog 2 (P.quotUniv 1)) w +
        packedWords (P.numNodes 1) (2 * descFieldBits P + 1) w) := by
    dsimp only [fullSpaceWords]
    rw [packOffset_physPrefixLens]
    dsimp only [physPrefixLens, physPortWords, coreWords, cfgWords, P]
    omega
  omega

/-- Under weak `U ≤ 2 ^ w` and `V ≤ 2 ^ w` (with no extra lower bound on `w`), the full packed
footprint lies strictly below `5 * n * w` and fits in a `w`-bit word. -/
theorem fits_fullSpaceWords {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) :
    fullSpaceWords h w < 5 * n * w ∧ Fits w (fullSpaceWords h w) := by
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hp := h.mul_param_le_log le_rfl
  have hL_lt : Nat.log 2 n < w :=
    (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr (by omega)
  have hib : infoBits U V n ≤ 2 * n * w := infoBits_le_two_mul_mul hU hV
  have hfs := fullSpaceWords_le (w := w) h
  have hdiv : (infoBits U V n + (layoutSpaceConst + 28) * R + w - 1) / w ≤
      infoBits U V n + (layoutSpaceConst + 28) * R + w :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ 1)
  have hRw : (layoutSpaceConst + 28) * R ≤ n * w :=
    (Nat.mul_le_mul (show layoutSpaceConst + 28 ≤ w by
      dsimp only [layoutSpaceConst]
      omega) h.redundancy_le).trans_eq (Nat.mul_comm w n)
  have hw_nw : w ≤ n * w := Nat.le_mul_of_pos_left w (by omega)
  have h8 := validRegime_eight_mul_n_mul_w_lt_two_pow h hU
  have h2a := Nat.mul_assoc 2 n w
  have h5a := Nat.mul_assoc 5 n w
  have h8a := Nat.mul_assoc 8 n w
  exact ⟨by omega, show fullSpaceWords h w < 2 ^ w by omega⟩

/-! ## Section 3: Read-Only Configuration Table -/

/-- Canonical `36`-word configuration table for `canonicalTreeLayout h w 0` and
`coreRadixBases h w`, returning `0` for indices `≥ 36`. Slots `0..1` store `U - 1` and `V - 1` so
`U = 2 ^ w` and `V = 2 ^ w` fit in `w` bits; slots `2..15` store `tl.fe` (with `w` at slot `2`);
slots `16..25` store the static slot-decode fields; slots `26..32` store the Pass-2 workspace bit
offsets; and slots `33..35` store `coreRadixBases h w`. -/
@[expose] def canonicalCfgWord (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w i : ℕ) : ℕ :=
  let tl := canonicalTreeLayout h w 0
  let rb := coreRadixBases h w
  match i with
  | 0 => U - 1 | 1 => V - 1
  | 2 => tl.fe.w | 3 => tl.fe.streamBase | 4 => tl.fe.forestBitOff
  | 5 => tl.fe.numRoots | 6 => tl.fe.tableCap1 | 7 => tl.fe.poolCap
  | 8 => tl.fe.slabSize | 9 => tl.fe.ptrBits | 10 => tl.fe.quot1Bits
  | 11 => tl.fe.valBits | 12 => tl.fe.fpBits | 13 => tl.fe.valLaneBits
  | 14 => tl.fe.tMin | 15 => tl.fe.nSlice
  | 16 => tl.dfs.depth | 17 => tl.dl.cumBranchBitsDepth | 18 => tl.dfs.descBaseOff
  | 19 => tl.dfs.descFieldBits | 20 => tl.wl.workRootOverflowSlotsOff
  | 21 => tl.wl.workMaxItems | 22 => tl.dl.payloadBaseOff | 23 => tl.dl.leafSlotsBaseOff
  | 24 => tl.mm.nLeaf | 25 => tl.sp.memBits
  | 26 => tl.wl.workRadixArrOff | 27 => tl.wl.workRadixTmpOff | 28 => tl.wl.workRadixCntOff
  | 29 => tl.wl.workBucketCntOff | 30 => tl.wl.workRootOverflowCntOff
  | 31 => tl.wl.workSubtreeItemsOff | 32 => tl.wl.workRKeysOff
  | 33 => rb.keysBase | 34 => rb.tmpKeysBase | 35 => rb.cntBase
  | _ => 0

/-- Representation predicate asserting that address space `b` exposes the `36` canonical
configuration words in `[0, cfgWords)`. -/
@[expose] def CfgRep (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (b : Cslib.WordRAM.AddressSpace) : Prop :=
  cfgWords ≤ b.frontier ∧ ∀ i < cfgWords, b.mem i = canonicalCfgWord h w i

private theorem canonicalCfgWord_fe_fits {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hrf : RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w 0).fe
      ⟨fun _ => 0, totalSpaceWords h w⟩)
    (hsp_fit : Fits w (totalSpaceWords h w))
    (j : Fin 14) : Fits w (canonicalCfgWord h w (2 + j.val)) := by
  obtain ⟨hfbo, hnr, -, -, hfp, -, hvl, htm, -, -, htc, -, hpc, hsl, -, hpb, hqb, hnsl⟩ :=
    rootForest_subterms_lt_pow hrf
  have h2 {x : ℕ} (hx : 2 * x < 2 ^ w) : x < 2 ^ w := by omega
  have ht8 := hrf.tMin_ge
  exact match j with
  | ⟨0, _⟩ => Nat.lt_two_pow_self | ⟨7, _⟩ => hpb | ⟨8, _⟩ => hqb | ⟨13, _⟩ => hnsl
  | ⟨1, _⟩ => ((Nat.le_add_right _ _).trans hrf.frontier_le).trans_lt hsp_fit
  | ⟨2, _⟩ => (show (canonicalTreeLayout h w 0).fe.forestBitOff <
      2 ^ (canonicalTreeLayout h w 0).fe.w by omega)
  | ⟨3, _⟩ => h2 hnr | ⟨6, _⟩ => h2 hsl | ⟨12, _⟩ => h2 htm
  | ⟨4, _⟩ => (Nat.lt_succ_self _).trans htc | ⟨5, _⟩ => (Nat.lt_succ_self _).trans hpc
  | ⟨9, _⟩ => hrf.valBits_le.trans_lt Nat.lt_two_pow_self
  | ⟨10, _⟩ => (Nat.le_add_right _ 8).trans_lt hfp
  | ⟨11, _⟩ => (Nat.le_mul_of_pos_left _ (by omega)).trans_lt hvl

/-- Every entry of `canonicalCfgWord h w` fits in `w` bits under weak `U ≤ 2 ^ w` and `V ≤ 2 ^ w`,
including the boundary `U = V = 2 ^ w`. -/
theorem canonicalCfgWord_fits {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (i : ℕ) : Fits w (canonicalCfgWord h w i) := by
  let P := canonicalSchedule h
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hV1 := h.val_pos
  have hn_lt : n < 2 ^ w := by omega
  obtain ⟨-, hfit_tb, -⟩ := fits_layoutTotalBits_and_space h hU hV
  have hcut (k : ℕ) : Fits w (coreStreamCut h k) :=
    ((coreStreamCut_mono h (Nat.le_add_right k 26)).trans (Nat.sub_le _ 1)).trans_lt hfit_tb
  have hcw_fit : Fits w (coreWords h w) :=
    (physPrefixLens_le_fullSpaceWords h w ⟨1, by decide⟩).trans_lt (fits_fullSpaceWords h hU hV).2
  have hrb : (coreRadixBases h w).keysBase ≤ coreWords h w ∧
      (coreRadixBases h w).tmpKeysBase ≤ coreWords h w ∧
      (coreRadixBases h w).cntBase ≤ coreWords h w := by
    dsimp only [coreRadixBases, coreWords]
    omega
  obtain ⟨hrb0, hrb1, hrb2⟩ := hrb
  have hrf := Ops.canonical_rootForestEnvValid (base := 0)
    (s := ⟨fun _ => 0, totalSpaceWords h w⟩) h hU hV (Nat.zero_add _).le
  have hfe := canonicalCfgWord_fe_fits h hrf (hrb0.trans_lt hcw_fit)
  obtain ⟨hfb1, hfb_w⟩ := canonical_descFieldBits_bounds h hU
  have hds := (desc_in_tabs P).2
  obtain ⟨-, hpay, hlsl⟩ := valStore_subregion_le h
  have hlsl_fit : Fits w (leafSlotsBaseOffOf h) := (hlsl.trans (Nat.sub_le _ 1)).trans_lt hfit_tb
  exact match i with
  | 0 => (show U - 1 < 2 ^ w by omega) | 1 => (show V - 1 < 2 ^ w by omega)
  | 2 => hfe 0 | 3 => hfe 1 | 4 => hfe 2 | 5 => hfe 3 | 6 => hfe 4 | 7 => hfe 5 | 8 => hfe 6
  | 9 => hfe 7 | 10 => hfe 8 | 11 => hfe 9 | 12 => hfe 10 | 13 => hfe 11 | 14 => hfe 12
  | 15 => hfe 13
  | 16 => ((Nat.le_succ _).trans (((Nat.le_mul_of_pos_right _
      (Nat.mul_pos (by decide : 0 < 24) hfb1)).trans
      (Nat.le_add_left _ _)).trans hds)).trans_lt (hcut 4)
  | 17 => ((Nat.lt_two_pow_self (n := P.cumBranchBits P.depth)).trans_le
      ((P.numNodes_le_cap le_rfl).trans_eq (canonicalSchedule_cap h))).trans hn_lt
  | 18 => ((Nat.le_add_right _ _).trans hds).trans_lt (hcut 4)
  | 19 => hfb_w.trans_lt Nat.lt_two_pow_self | 20 => hcut 21
  | 21 => (canonical_workMax_lt_two_pow_ptrBits h).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hrf.ptrBits_le)
  | 22 => hpay.trans_lt hlsl_fit | 23 => hlsl_fit
  | 24 => ((P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).1.trans
      ((Nat.le_mul_of_pos_left _ (P.numNodes_pos P.depth)).trans
        ((P.numNodes_mul_nFloor_le_cap le_rfl).trans_eq (canonicalSchedule_cap h)))).trans_lt hn_lt
  | 25 => (((Nat.le_mul_of_pos_left _ (P.nLow_pos le_rfl)).trans
      (Nat.le_mul_of_pos_left _ (P.numNodes_pos P.depth))).trans
      ((Nat.le_add_left _ (leafSlotsBaseOffOf h)).trans (Nat.le_succ _))).trans_lt hfit_tb
  | 26 => hcut 13 | 27 => hcut 14 | 28 => hcut 15 | 29 => hcut 17
  | 30 => hcut 20 | 31 => hcut 16 | 32 => hcut 22
  | 33 => hrb0.trans_lt hcw_fit | 34 => hrb1.trans_lt hcw_fit | 35 => hrb2.trans_lt hcw_fit
  | _ + 36 => fits_zero w

/-! ## Section 4: Flat Decoding and `coreSig`-to-Flat Compilation -/

/-- Decode the seven physical ports from flat memory `[0, L)` packed at runtime base `base` with
prefix lengths `lp := physPrefixLens h w`. When `L = base + fullSpaceWords h w`, the tail port
`rKeys` has exact frontier `physPortWords h w .rKeys`; for larger `L`, it covers the remaining
suffix `[base + packOffset lp 6, L)`; when `base + packOffset lp 6 ≤ L < base + fullSpaceWords h w`,
`rKeys` is truncated to frontier `L - (base + packOffset lp 6)` (and to `0` for smaller `L`). -/
@[expose] def decodePhysStore (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base L : ℕ) (mem : ℕ → ℕ) : AddressSpaceStore PhysPort :=
  let host := Cslib.WordRAM.AddressSpace.ofMem w L mem
  let lp := physPrefixLens h w
  fun p => match p.toPack with
    | .inl j => host.slice (base + packOffset lp j.val) (lp j)
    | .inr () => host.slice (base + packOffset lp 6) (L - (base + packOffset lp 6))

private theorem slice_prependBank_add {r : ℕ} (pre : Fin r → ℕ)
    (b : Cslib.WordRAM.AddressSpace) (off len : ℕ) :
    (prependBank pre b).slice (r + off) len = b.slice off len :=
  Cslib.WordRAM.AddressSpace.ext rfl (by
    dsimp only [Cslib.WordRAM.AddressSpace.slice, prependBank]
    omega) (funext fun i => by
    dsimp only [Cslib.WordRAM.AddressSpace.slice, prependBank]
    by_cases hi : i < len ∧ off + i < b.frontier
    · rw [ite_eq_left ⟨hi.1, by omega⟩, ite_eq_left hi,
        show r + off + i = off + i + r by omega, prependMem_add]
    · rw [ite_eq_right (fun ⟨h1, h2⟩ => hi ⟨h1, by omega⟩), ite_eq_right hi])

/-- Packing round-trip for `decodePhysStore`: for any runtime offset `base`, `w`-fitting prefix
`pre : Fin base → ℕ`, trailing memory `rest`, and bounded seven-port store `st` whose ports have
width `w` and canonical frontiers `physPortWords h w` (with `w`-fitting prefix-port lengths), there
is a flat memory `mem` that fits in `w` bits on `[0, L)`, equals `pre` on `[0, base)` and `rest` on
`[L, ∞)`, carries `HasPackHeaderAt base (physPrefixLens h w)`, and decodes verbatim to `st` at
`L = base + fullSpaceWords h w`. -/
theorem exists_pack_decodePhysStore {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (pre : Fin base → ℕ) (rest : ℕ → ℕ) (st : AddressSpaceStore PhysPort)
    (hpre : ∀ j, Fits w (pre j))
    (hfit : ∀ i : Fin 6, Fits w (physPrefixLens h w i))
    (hw : ∀ p, (st p).width = w)
    (hfr : ∀ p, (st p).frontier = physPortWords h w p)
    (hbd : st.Bounded) :
    let L := base + fullSpaceWords h w
    ∃ mem : ℕ → ℕ,
      (∀ a < L, Fits w (mem a)) ∧
      (∀ j : Fin base, mem j.val = pre j) ∧
      (∀ a, L ≤ a → mem a = rest a) ∧
      HasPackHeaderAt base (physPrefixLens h w)
        (Cslib.WordRAM.AddressSpace.ofMem w L mem) ∧
      decodePhysStore h w base L mem = st := by
  intro L
  let pOf : Fin 6 → PhysPort
    | ⟨0, _⟩ => .cfg | ⟨1, _⟩ => .core | ⟨2, _⟩ => .rootPref
    | ⟨3, _⟩ => .bridgeSeed | ⟨4, _⟩ => .overflowCnt | ⟨5, _⟩ => .overflowSlots
  let banks : Fin 6 → Cslib.WordRAM.AddressSpace := fun i => st (pOf i)
  have hbanks_fr : (fun i => (banks i).frontier) = physPrefixLens h w := funext fun
    | ⟨0, _⟩ => hfr .cfg | ⟨1, _⟩ => hfr .core | ⟨2, _⟩ => hfr .rootPref
    | ⟨3, _⟩ => hfr .bridgeSeed | ⟨4, _⟩ => hfr .overflowCnt | ⟨5, _⟩ => hfr .overflowSlots
  let host := prependBank pre (packBank banks (st .rKeys))
  have htw : (st .rKeys).width = w := hw .rKeys
  have hhost_fr : host.frontier = L := by
    change (packBank banks (st .rKeys)).frontier + base =
      base + (packOffset (physPrefixLens h w) 6 + physPortWords h w .rKeys)
    rw [packBank_frontier, hbanks_fr, hfr .rKeys, Nat.add_comm _ base]
  have hhost_bd : host.Bounded :=
    ((hbd .rKeys).packBank (pre := banks)
      (fun i a ha => Eq.mp (congrArg (Fits · ((banks i).mem a)) ((hw (pOf i)).trans htw.symm))
        ((hbd (pOf i)).1 a ha))
      (fun i => Eq.mpr (congrArg (Fits · (banks i).frontier) htw)
        ((congrFun hbanks_fr i).le.trans_lt (hfit i)))
    ).prependBank (fun j => Eq.mpr (congrArg (Fits · (pre j)) htw) (hpre j))
  let mem : ℕ → ℕ := fun a => if a < L then host.mem a else rest a
  have hof : Cslib.WordRAM.AddressSpace.ofMem w L mem = host :=
    Cslib.WordRAM.AddressSpace.ext_of_zero_above
      (fun a (ha : L ≤ a) => ite_eq_right (Nat.not_lt_of_ge ha)) hhost_bd.2
      htw.symm hhost_fr.symm
      (fun a (ha : a < L) =>
        (show (if a < L then mem a else 0) = mem a from ite_eq_left ha).trans (ite_eq_left ha))
  have hslice (j : Fin 6) : (Cslib.WordRAM.AddressSpace.ofMem w L mem).slice
      (base + packOffset (physPrefixLens h w) j.val) (physPrefixLens h w j) = banks j := by
    rw [hof, slice_prependBank_add, ← hbanks_fr]
    exact slice_packBank_prefix banks j ((hw (pOf j)).trans htw.symm) (hbd (pOf j)).2
  refine ⟨mem,
    fun a ha => Eq.mpr (congrArg (Fits w) (show mem a = host.mem a from ite_eq_left ha))
      (Eq.mp (congrArg (Fits · (host.mem a)) htw) (hhost_bd.mem_fits a)),
    fun j => (show mem j.val = host.mem j.val from
        ite_eq_left (j.isLt.trans_le (Nat.le_add_right base (fullSpaceWords h w)))).trans
      (prependMem_lt pre (packBank banks (st .rKeys)).mem j),
    fun a ha => ite_eq_right (Nat.not_lt_of_ge ha), ?_, ?_⟩
  · rw [hof]
    refine ⟨(Nat.add_le_add_left (Nat.le_add_right _ _) base).trans_eq hhost_fr.symm, fun i => ?_⟩
    change prependMem pre (packBank banks (st .rKeys)).mem (base + i.val) = physPrefixLens h w i
    rw [Nat.add_comm base i.val, prependMem_add]
    exact ((hasPackHeader_packBank banks (st .rKeys)).2 i).trans (congrFun hbanks_fr i)
  · exact funext fun p => match p with
    | .cfg => hslice 0 | .core => hslice 1 | .rootPref => hslice 2
    | .bridgeSeed => hslice 3 | .overflowCnt => hslice 4 | .overflowSlots => hslice 5
    | .rKeys => by
      dsimp only [decodePhysStore, PhysPort.toPack]
      have htf : L - (base + packOffset (physPrefixLens h w) 6) = (st .rKeys).frontier :=
        ((congrArg (· - _) (Nat.add_assoc base _ _).symm).trans
          (Nat.add_sub_cancel_left _ _)).trans (hfr .rKeys).symm
      rw [hof, slice_prependBank_add, htf, ← hbanks_fr]
      exact slice_packBank_tail banks (tail := st .rKeys) (hbd .rKeys).2

end Layout

/-- Register layout connecting an `r_c`-register `coreSig` callee through `PackRegs 6 r_c r_p`
(`r_c + 14` slots plus external `rBase0`) and `Code.toFlat` into an `r'`-register flat machine. -/
structure CoreFlatRegs (r_c r_p r' : ℕ) where
  /-- Packed `r_c + 14`-register layout for the six prefix ports and tail port. -/
  pack : PackRegs 6 r_c r_p
  /-- External register holding the runtime base offset `base`. -/
  rBase0 : Fin r_p
  /-- `rBase0` sits outside `pack.slot`. -/
  rBase0_notMem : rBase0 ∉ Set.range pack.slot
  /-- Embedding of the `r_p` packed-caller registers into the flat machine. -/
  rm : Fin r_p → Fin r'
  /-- `rm` is injective. -/
  rm_inj : Function.Injective rm
  /-- Flat register holding the host frontier `L`. -/
  rLen : Fin r'
  /-- `rLen` sits outside `Set.range rm`. -/
  rLen_notMem : rLen ∉ Set.range rm
  /-- Flat register supplying the stored cell width `w` when `Op.addressSpaceWidth` occurs. -/
  rW : Fin r'
  /-- `rW` sits outside `Set.range rm`. -/
  rW_notMem : rW ∉ Set.range rm

/-- Computably lower a two-port `coreSig` program into the seven-port `Sum.elim` signature via
`Code.mapPort`, wrap it with `packWithHeaderAt` (`k = 6`), and lower to flat `Cslib.WordRAM.Code`
via `Code.toFlat`. -/
def compileCoreToFlat {B : Basis} {r_c r_p r' : ℕ}
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    (code : Cslib.WordRAM.AddressSpace.Code coreSig B r_c) : Cslib.WordRAM.Code B r' :=
  (packWithHeaderAt (σ := flatHostSig) () physPrefixSig physPrefixSig_le_fixed
    physPrefixSig_le_fixed φ rg.pack rg.rBase0
    (code.mapPort coreToPack coreSig_le_packed)).toFlat le_rfl rg.rm rg.rLen rg.rW

/-- `compileCoreToFlat` preserves `¬ReadsWidth`. -/
theorem compileCoreToFlat_not_readsWidth {B : Basis} {r_c r_p r' : ℕ}
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    {code : Cslib.WordRAM.AddressSpace.Code coreSig B r_c} (hc : ¬code.ReadsWidth) :
    ¬(compileCoreToFlat φ rg code).ReadsWidth :=
  mt (Cslib.WordRAM.AddressSpace.Code.readsWidth_toFlat ..).mp
    (packWithHeaderAt_not_readsWidth () physPrefixSig _ _ φ rg.pack rg.rBase0
      (mt (Cslib.WordRAM.AddressSpace.Code.readsWidth_mapPort ..).mp hc))

/-- Deterministic flat soundness of `compileCoreToFlat`: runs in at most `26 + 3 * T` steps inside
`[0, L)`, modifies only `Finset.range L`, preserves `[0, base)`, the `6`-word header, `cfg`, all
five bridge ports, and every flat register outside `Set.range (rg.rm ∘ rg.pack.slot)`. -/
theorem compileCoreToFlat_execBounded {U V n R p_min q_min p_max q_max : ℕ}
    {B : Basis} {r_c r_p r' w base L T : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (φ : exactAdditive.Simulates B) (rg : CoreFlatRegs r_c r_p r')
    {code : Cslib.WordRAM.AddressSpace.Code coreSig B r_c}
    {x₀ : Cslib.WordRAM.Data r'}
    {post : Cslib.WordRAM.AddressSpace.Data CorePort r_c → (CorePort → ℕ) → Prop}
    (hx₀ : x₀.Bounded w)
    (hb0 : x₀.regs (rg.rm rg.rBase0) = base)
    (hLen : x₀.regs rg.rLen = L) (hW : x₀.regs rg.rW = w)
    (hhdr : HasPackHeaderAt base (physPrefixLens h w)
      (Cslib.WordRAM.AddressSpace.ofMem w L x₀.mem))
    (hcode : CodeExecPeak w code
      ⟨x₀.regs ∘ rg.rm ∘ rg.pack.regMap,
        fun | .cfg => decodePhysStore h w base L x₀.mem .cfg
            | .core => decodePhysStore h w base L x₀.mem .core⟩ post T) :
    ∃ (y_c : Cslib.WordRAM.AddressSpace.Data CorePort r_c) (pk : CorePort → ℕ)
      (z : Cslib.WordRAM.Data r'),
      post y_c pk ∧
      ExecBounded w L (compileCoreToFlat φ rg code) x₀ z (26 + 3 * T) ∧
      z.Bounded w ∧
      Cslib.WordRAM.Modifies (Finset.range L) x₀.mem z.mem ∧
      (∀ a < base, z.mem a = x₀.mem a) ∧
      HasPackHeaderAt base (physPrefixLens h w)
        (Cslib.WordRAM.AddressSpace.ofMem w L z.mem) ∧
      decodePhysStore h w base L z.mem .core = y_c.addressSpaces .core ∧
      (∀ p : PhysPort, p ≠ .core →
        decodePhysStore h w base L z.mem p = decodePhysStore h w base L x₀.mem p) ∧
      (∀ c : Fin r_c, z.regs (rg.rm (rg.pack.regMap c)) = y_c.regs c) ∧
      (∀ j : Fin r', j ∉ Set.range (rg.rm ∘ rg.pack.slot) → z.regs j = x₀.regs j) := by
  let lp := physPrefixLens h w
  let host₀ := AddressSpace.ofMem w L x₀.mem
  let x₂ : AddressSpace.Data Unit r_p := ⟨x₀.regs ∘ rg.rm, fun () => host₀⟩
  let x₁ := packDecodeAt () base lp rg.pack x₂
  let x_c : AddressSpace.Data CorePort r_c := ⟨x₀.regs ∘ rg.rm ∘ rg.pack.regMap,
    fun | .cfg => x₁.addressSpaces (.inl 0) | .core => x₁.addressSpaces (.inl 1)⟩
  have hemb : x_c.embedPort coreToPack x₁.addressSpaces = x₁ := AddressSpace.Data.ext rfl <|
    funext fun j => (Classical.em (j ∈ Set.range coreToPack)).elim
      (fun ⟨q, hq⟩ => hq ▸ (coreToPack_inj.extend_apply _ _ q).trans (by cases q <;> rfl))
      (Function.extend_apply' _ _ j)
  have hcode' : CodeExecPeak w code x_c post T := hcode
  have hmap := hcode'.mapPort coreToPack coreToPack_inj coreSig_le_packed x₁.addressSpaces
  rw [hemb] at hmap
  have hinr : Sum.inr () ∉ Set.range coreToPack := fun ⟨q, hq⟩ => by cases q <;> cases hq
  have htail_fr : (x₁.addressSpaces (.inr ())).frontier = L - (base + packOffset lp 6) :=
    Nat.min_self _
  have h1 : base + packOffset lp 6 ≤ L := hhdr.1
  have hfitL : Fits w L := hLen.symm.le.trans_lt (hx₀.1 rg.rLen)
  have hpk := packWithHeaderAt_execPeak (σ := flatHostSig) (x₂ := x₂) () physPrefixSig
    physPrefixSig_le_fixed physPrefixSig_le_fixed φ rg.pack rg.rBase0_notMem hb0 hhdr hmap
    (fun _ _ ⟨_, _, _, _, hpe⟩ => by
      rwa [hpe, embedPeak_apply_notMem _ _ _ hinr, htail_fr, Nat.add_sub_cancel' h1])
  obtain ⟨y₂, _, ⟨_, _, ⟨y_c, pk, hpost, rfl, _⟩, hreg, hout, hexit, _⟩, hex, hmod⟩ :=
    AddressSpace.Code.toFlat_execBounded (L := L) (x := x₂) (x₀ := x₀) le_rfl rg.rm_inj
      rg.rLen_notMem rg.rW_notMem rfl (fun _ => rfl) (fun _ ha => (ite_eq_left ha).symm)
      (fun _ _ _ => hLen) (fun _ _ _ => hW) hpk
  have hybd := hexit.bounded () (AddressSpace.ofMem_bounded (fr := L) fun a _ => hx₀.2 a)
  have htail_eq := hexit.tail_eq.trans (Function.extend_apply' _ _ _ hinr)
  have hsub : (y₂.addressSpaces ()).frontier - (base + packOffset lp 6) = _ :=
    (Nat.min_self _).symm.trans ((congrArg AddressSpace.frontier htail_eq).trans htail_fr)
  have hyfr : (y₂.addressSpaces ()).frontier = L := (Nat.add_sub_cancel' hexit.header.1).symm.trans
    ((congrArg (base + packOffset lp 6 + ·) hsub).trans (Nat.add_sub_cancel' h1))
  let z := embedFlat rg.rm L x₀ y₂
  have hy_eq : AddressSpace.ofMem w L z.mem = y₂.addressSpaces () :=
    AddressSpace.ext_of_zero_above (fun a (ha : L ≤ a) => ite_eq_right (Nat.not_lt_of_ge ha))
      hybd.2 (hexit.width_eq ()).symm hyfr.symm
      (fun a (ha : a < L) => (ite_eq_left ha).trans (ite_eq_left ha))
  refine ⟨y_c, pk, z, hpost, hex, hex.bounded hx₀, hmod, fun a ha => ?_,
    Eq.mpr (congrArg (HasPackHeaderAt base lp) hy_eq) hexit.header, ?_, fun p hp => ?_,
    fun c => (embedFlat_regs_apply rg.rm_inj (rg.pack.regMap c)).trans (hreg c),
    fun j hj => (Classical.em (j ∈ Set.range rg.rm)).elim
      (fun ⟨i, hi⟩ => hi ▸ (embedFlat_regs_apply rg.rm_inj i).trans
        (hout i fun ⟨s, hs⟩ => hj ⟨s, (congrArg rg.rm hs).trans hi⟩)) embedFlat_regs_of_notMem⟩
  · have haL : a < L := ha.trans_le ((Nat.le_add_right _ _).trans h1)
    exact (ite_eq_left haL).trans ((hexit.below_eq a ha).trans (ite_eq_left haL))
  · exact (congrArg (fun b => b.slice (base + packOffset lp (1 : Fin 6).val) (lp 1)) hy_eq).trans
      ((hexit.prefix_eq 1).trans (coreToPack_inj.extend_apply _ _ .core))
  · dsimp only [decodePhysStore]
    rw [hy_eq]
    cases p with
    | cfg => exact hexit.prefix_preserved 0 rfl
    | core => exact absurd rfl hp
    | rootPref | bridgeSeed | overflowCnt | overflowSlots =>
      exact (hexit.prefix_eq _).trans
        (Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => by cases q <;> exact absurd hq (by decide))
    | rKeys =>
      exact (congrArg (fun m => (y₂.addressSpaces ()).slice (base + packOffset lp 6)
        (m - (base + packOffset lp 6))) hyfr.symm).trans htail_eq

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

end
