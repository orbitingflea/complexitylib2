/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace.Base
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Equivalence of `TreeMemRep` and Recursive `TreeStoreRep`

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.2 and 5.6). Re-exports `SubtreeSpace.Base` and proves
component-wise equivalences between flat canonical predicates and projected `coreLayout` views,
`rootForestPot_congr`, and the full equivalence `treeMemRep_iff_treeStoreRep` under `U ≤ 2 ^ w`
(without assuming `Memory.WellFormed` on the backing memory map), together with single-node-slot,
non-workspace, and whole-bitstream `TreeMemRep` framing lemmas.

Where shared flat congruence lemmas already restrict read widths (`MinimapTransRep.congr`,
`extractPerm_congr`, `rootForestPot_eq_of_hdr_dir`), transfers reuse them directly; for the
remaining predicates whose flat congruence lemmas quantify over arbitrary read widths (which can
observe bits above `w` in non-well-formed backing words), each transfer proves its own width-`≤ w`
read bounds directly from `U ≤ 2 ^ w` and `V ≤ 2 ^ w` (with `V ≤ 2 ^ w` supplied by
`TreeMemRep.val_le_two_pow` and `TreeStoreRep.val_le_two_pow`).

## Main definitions

* `coreView`: projected `CoreRegion` address-space store of flat memory `mem` at `base` with
  frontier `base + totalSpaceWords h w`.

## Main results

* `clmulRep_core_iff`, `innerTableRep_core_iff`, `waitRep_core_iff`, `splitLeafRep_core_iff`,
  `rootStorageRep_core_iff`: component equivalences between flat canonical predicates and
  projected `coreLayout` views.
* `rootForestPot_congr`: `rootForestPot` invariance under equal `toBits` views of the `rootMeta`
  and `rootPoolDir` ports (requiring only `U ≤ 2 ^ w`).
* `treeMemRep_iff_treeStoreRep`: full equivalence between `Layout.TreeMemRep` and `TreeStoreRep`
  on `(coreLayout h w base).get (ofMemStore w fr mem)`.
* `treeMemRep_of_node_slots`: preserves `TreeMemRep` and `rootForestPot` across memory
  mutations confined to the workspace `[workTmpHdrOffOf P, forestBitOffOf P)` and selected
  `NodeSlot`s of one node `(ℓ, u)` (`2 ≤ ℓ ≤ depth`), checked via single-bit agreement outside.
* `congrTreeMemRep_nonwork`, `congrTreeMemRep_stream`: non-workspace and whole-bitstream
  preservation of both `TreeMemRep` and `rootForestPot` under `U ≤ 2 ^ w`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace

open Cslib.WordRAM Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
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
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp (mul_add_lt_mul_bound)
open Cslib.Tactic
open scoped BigOperators

/-! ## Section 1: Read Helpers -/

private theorem readBitsAt_packWords (t : AddressSpace) {off k w : ℕ} (hkw : k ≤ w) :
    readBitsAt 0 off k w (t.packWords w) = t.readBits off k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (Nat.lt_one_iff.mp (readBitsAt_lt _ _ 0 _ _)).trans
      (Nat.lt_one_iff.mp (Nat.ofBits_lt_two_pow _)).symm
  · have hw : 0 < w := lt_of_lt_of_le hk hkw
    rw [readBitsAt, readBitSlice_packWords t (Nat.mod_lt off hw) hkw,
      Nat.zero_add, Nat.mul_comm (off / w) w, Nat.div_add_mod]

private theorem readBitsAt_zero_const {sb len w M : ℕ} (hlen : len ≤ w) (hM : M < 2 ^ len) :
    readBitsAt sb 0 len w (fun _ => M) = M := by
  dsimp only [readBitsAt, readBitSlice]
  rw [Nat.zero_mod, Nat.sub_zero, Nat.min_eq_left hlen, Nat.sub_self len, Nat.pow_zero,
    Nat.sub_self 1, Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero, Nat.shiftRight_zero,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hM]

private theorem readBitsAt_prepend_zero (t : AddressSpace) {r off k w : ℕ}
    (hge : r ≤ off) (hkw : k ≤ w) :
    readBitsAt 0 off k w
      ((AddressSpace.prependBank (fun _ : Fin r => 0) t.toBits).packWords w) =
    t.readBits (off - r) k := by
  have hz : (fun _ : Fin r => (0 : ℕ)) =
      fun i : Fin r => (AddressSpace.empty 1).toBits.mem i.val :=
    funext fun _ => by
      dsimp only [AddressSpace.empty, AddressSpace.toBits]
      rw [Nat.zero_mul, ite_eq_right (Nat.not_lt_zero _)]
  rw [readBitsAt_packWords _ hkw, hz]
  exact (readBits_prepend_toBits (AddressSpace.empty 1) t r).2 hge

private theorem readBitsAt_shift_base (sb off k w : ℕ) (mem : ℕ → ℕ) :
    readBitsAt 0 off k w (fun a => mem (sb + a)) = readBitsAt sb off k w mem := by
  dsimp only [readBitsAt, readBitSlice]
  rw [Nat.zero_add, Nat.add_assoc]

private theorem shiftLeft_add_div_mod {q cb v : ℕ} (hv : v < 2 ^ cb) :
    ((q <<< cb) + v) / 2 ^ cb = q ∧ ((q <<< cb) + v) % 2 ^ cb = v := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos cb),
    Nat.div_eq_of_lt hv, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  exact ⟨rfl, rfl⟩

private theorem leaf_header_div_eq_subset (P : TreeSchedule) (ln : P.LeafNode) :
    ln.toFixedEncoded.header.val / leafSpillRadix P ^ leafN P =
      (Cslib.BitString.subsetEquiv (2 ^ P.idBits P.depth) (P.nLow P.depth)
        ⟨ln.dom, ln.card_dom⟩).val := by
  have hK := Spillover.spillUniv_pos (Nat.mul_pos (P.quotUniv_pos P.depth) P.val_pos) (leafN P)
  have hdiv := Minimap.val_eq_headerEquiv_symm ln.toFixedEncoded.header
  dsimp only [leafSpillRadix, leafX, leafN] at hdiv hK ⊢
  rw [hdiv, Nat.add_mul_div_left _ _ (Nat.pow_pos hK),
    Nat.div_eq_of_lt (finFunctionFinEquiv _).isLt, Nat.zero_add]
  exact congrArg (fun S => (Cslib.BitString.subsetEquiv _ _ S).val)
    (Subtype.ext (Minimap.activeSet_eq_headerEquiv_symm ln.toFixedEncoded).symm)

section Equiv

variable {U V n R p_min q_min p_max q_max : ℕ}

/-! ## Section 2: Component Equivalences on `coreLayout` -/

private theorem readBits_core_span {w fr base off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (p : BitSpan CoreRegion)
    (hfit : coreStreamCut h p.port.toFin.val + p.off + p.len ≤
      coreStreamCut h (p.port.toFin.val + 1))
    (hle : off + k ≤ p.len) (hkw : k ≤ w)
    (hfr : base + totalSpaceWords h w ≤ fr) (mem : ℕ → ℕ) :
    (p.get ((coreLayout h w base).get (ofMemStore w fr mem))).readBits off k =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        (coreStreamCut h p.port.toFin.val + p.off + off) k w mem := by
  rw [BitSpan.readBits_get p _ hle,
    readBits_core_stream h (r := p.port) (off := p.off + off) hkw (by omega) hfr mem,
    Nat.add_assoc (coreStreamCut h p.port.toFin.val)]
  rfl

private theorem basic_widths_of_hU {w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    0 < w ∧ Nat.log 2 n < w ∧ ptrBitsOf (canonicalSchedule h) ≤ w := by
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hL : Nat.log 2 n < w := Nat.log_lt_of_lt_pow (by omega) (by omega)
  refine ⟨Nat.zero_lt_of_lt hL, hL, Nat.clog_le_of_le_pow ?_⟩
  rw [canonicalSchedule_cap h]
  omega

private theorem seed_span_core_eq {w fr base ℓ u : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ fr)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) (hu : u < (canonicalSchedule h).numNodes ℓ)
    (mem : ℕ → ℕ) :
    let P := canonicalSchedule h
    let p : BitSpan CoreRegion :=
      ⟨.seeds, (∑ j ∈ Finset.range ℓ, levelSeedSliceBits P j) + u * P.nodeHashSeedBits ℓ,
        P.nodeHashSeedBits ℓ⟩
    extractNodeSeed P ℓ 0 0 P.cap w
        ((p.get ((coreLayout h w base).get (ofMemStore w fr mem))).packWords w) =
      extractNodeSeed P ℓ (canonicalTreeLayout h w base).mm.streamBase
        (seedBaseOffOf P ℓ + u * P.nodeHashSeedBits ℓ) P.cap w mem := by
  intro P p
  obtain ⟨hw, -, -⟩ := basic_widths_of_hU h hU
  obtain ⟨hcl_w, hdt_w⟩ := canonical_seed_widths_le_w h hU
  rw [extractNodeSeed_eq_equiv P (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun hlt hdt => ⟨(hdt_w ℓ hlt).2 hdt, (hdt_w ℓ hlt).1⟩),
    extractNodeSeed_eq_equiv P (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun hlt hdt => ⟨(hdt_w ℓ hlt).2 hdt, (hdt_w ℓ hlt).1⟩)]
  congr 1
  funext j
  have hend := (seedBaseOffOf_add_nodeHashSeedBits_le P hℓ hu).1
  have hfit : coreStreamCut h p.port.toFin.val + p.off + p.len ≤
      coreStreamCut h (p.port.toFin.val + 1) := by
    change seedRegionOffOf P + p.off + p.len ≤ altSeedRegionOffOf P
    dsimp only [p, seedBaseOffOf] at hend ⊢
    omega
  have hj := j.isLt
  refine Fin.ext ?_
  dsimp only [extractBits]
  rw [Nat.zero_add, readBitsAt_packWords _ (k := 1) hw,
    readBits_core_span h p hfit (off := j.val) (k := 1) hj hw hfr mem]
  dsimp only [p, seedBaseOffOf]
  rw [show coreStreamCut h CoreRegion.seeds.toFin.val = seedRegionOffOf P from rfl,
    ← Nat.add_assoc (seedRegionOffOf P)]

/-- Equivalence between flat `ClmulTabRep` and the zero-based `ClmulTabRep` on `CoreRegion.clmul`
under `U ≤ 2 ^ w` (no `Memory.WellFormed` required). -/
theorem clmulRep_core_iff {w fr base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ fr) (mem : ℕ → ℕ) :
    ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem ↔
    ClmulTabRep 0 (clmulChunkBits (canonicalSchedule h).cap) w
      (((coreLayout h w base).get (ofMemStore w fr mem) .clmul).packWords w) := by
  let P := canonicalSchedule h
  let b := clmulChunkBits P.cap
  obtain ⟨hw, hL, -⟩ := basic_widths_of_hU h hU
  have h2b : 2 * b ≤ w := by
    have hcb := clmulChunkBits_le n
    have hL4 := h.four_le_log
    rw [max_eq_left h.two_le_n, max_eq_right (by omega : 1 ≤ Nat.log 2 n / 3)] at hcb
    dsimp only [b, P]
    rw [canonicalSchedule_cap h]
    omega
  obtain ⟨hoff, hlen⟩ := coreLayout_span_clmul h w base
  have hpw : 2 ^ (2 * b) * (2 * b) ≤ clmulWords P w * w := by
    have hm := mul_le_w_mul_packedWords (2 ^ (2 * b)) (2 * b) w hw
    rwa [Nat.mul_comm w] at hm
  have hfrw : (base + scratchWords P w + clmulWords P w) * w ≤ fr * w :=
    Nat.mul_le_mul_right w (by
      dsimp only [totalSpaceWords, P] at hfr ⊢
      omega)
  rw [Nat.add_mul] at hfrw
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  have hslot := StrideOmega.mul_add_le_of_lt (s := 2 * b) hi
  have hpos : (base + scratchWords P w + wordOffset (2 * b) w i) * w + bitOffset (2 * b) w i =
      (base + scratchWords P w) * w + i * (2 * b) := by
    rw [Nat.add_mul, Nat.add_assoc, wordOffset_mul_add_bitOffset]
  dsimp only [P, b, clmulLayout] at hpos hoff hlen hpw hfrw hslot h2b
  have hget := BitSpan.readBits_get ((coreLayout h w base).span .clmul) (ofMemStore w fr mem)
    (off := i * (2 * clmulChunkBits (canonicalSchedule h).cap))
    (k := 2 * clmulChunkBits (canonicalSchedule h).cap) (by omega)
  have hof := readBits_ofMem_eq_readBitSlice (fr := fr)
    (base := base + scratchWords (canonicalSchedule h) w)
    (wOff := wordOffset (2 * clmulChunkBits (canonicalSchedule h).cap) w i)
    (bOff := bitOffset (2 * clmulChunkBits (canonicalSchedule h).cap) w i)
    mem (bitOffset_lt hw) h2b (by omega)
  rw [StorageBackend.bitPacked_read, StorageBackend.bitPacked_read]
  dsimp only [clmulLayout, readPacked, canonicalTreeLayout, mkCanonicalDfsEnv, mkCanonicalScalars]
  rw [readBitSlice_packWords _ (bitOffset_lt hw) h2b, Nat.zero_add,
    wordOffset_mul_add_bitOffset, BitLayout.get, hget, hoff, ← hpos,
    show ofMemStore w fr mem ((coreLayout h w base).span .clmul).port =
      AddressSpace.ofMem w fr mem from rfl, hof]

/-- Equivalence between flat `InnerTableRep` at `(ℓ, u)` (`2 ≤ ℓ < depth`) and the zero-based
`.nodeMeta` and `.payload` predicates in `InnerNodeRep`. -/
theorem innerTableRep_core_iff {w fr base ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (hfr : base + totalSpaceWords h w ≤ fr)
    (tbl : StorageTable ((canonicalSchedule h).idBits ℓ) ((canonicalSchedule h).tableCap ℓ)
      ((canonicalSchedule h).quotUniv ℓ) (canonicalSchedule h).valBound)
    (mem : ℕ → ℕ) :
    let P := canonicalSchedule h
    let r := (coreLayout h w base).get (ofMemStore w fr mem)
    let v : AddressSpaceStore NodeSlot := fun f => (nodeSpanWith h .seeds ℓ u.val f).get r
    let qb := Nat.clog 2 (P.quotUniv ℓ)
    let vb := Nat.clog 2 P.valBound
    InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
      (P.quotUniv ℓ) P.valBound tbl mem ↔
    InnerTableMetaRep ⟨w, 0, 0, 0, P.tableCap ℓ, P.idBits ℓ, 0, 0⟩
      tbl.tableMeta ((v .nodeMeta).packWords w) ∧
    qb ≤ w ∧ vb ≤ w ∧
    (∀ i : Fin (P.tableCap ℓ), (tbl.tableMeta.slots i).isSome →
      (v .payload).readBits (i.val * (qb + vb)) qb = (tbl.payload i).1.val) ∧
    (∀ i : Fin (P.tableCap ℓ), (tbl.tableMeta.slots i).isSome →
      (v .payload).readBits (i.val * (qb + vb) + qb) vb = (tbl.payload i).2.val) := by
  intro P r v qb vb
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  let ie := nodeInnerTableEnv h w sb ℓ u.val
  have hvp := rootPoolVal_add_eq h
  have hmeta_rd (hmw : 2 * P.tableCap ℓ * (P.idBits ℓ + 4) ≤ w) :
      readBitsAt 0 0 (nodeInnerMetaBits P ℓ) w ((v .nodeMeta).packWords w) =
        readBitsAt sb ie.metaBitOff (innerMetaBits ie) w mem := by
    have hle : nodeInnerMetaBits P ℓ ≤ w :=
      (Nat.mul_le_mul_right _ (by omega : P.tableCap ℓ ≤ 2 * P.tableCap ℓ)).trans hmw
    obtain ⟨hmoff, hmlen⟩ := nodeSpan_inner_nodeMeta_eq h .seeds w sb hlt u.val
    dsimp only [v, r, P] at hle ⊢
    rw [readBitsAt_packWords _ hle, readBits_core_span h _
      (nodeSpanWith_fit h (Or.inl rfl) h2 hlt.le u.isLt .nodeMeta)
      ((Nat.zero_add _).trans hmlen.symm).le hle hfr mem, Nat.add_zero, hmoff]
    rfl
  have hpay_rd {off k : ℕ} (hle : off + k ≤ P.tableCap ℓ * (qb + vb)) (hkw : k ≤ w) :
      (v .payload).readBits off k = readBitsAt sb (ie.payloadBitOff + off) k w mem := by
    dsimp only [v, r, sb]
    rw [readBits_core_span h _ (nodeSpanWith_fit h (Or.inl rfl) h2 hlt.le u.isLt .payload)
      (off := off) (by
        simp only [nodeSpanWith, hlt, ↓reduceIte]
        exact hle) hkw hfr mem]
    congr 1
    simp only [nodeSpanWith, ite_eq_left hlt, ie, nodeInnerTableEnv]
    change rootPoolValOff (canonicalRootForestEnv h 0 0 (forestBitOffOf P)) + _ + _ = _
    dsimp only [P] at hvp ⊢
    omega
  have hqv (i : Fin (P.tableCap ℓ)) :
      i.val * (qb + vb) + qb ≤ P.tableCap ℓ * (qb + vb) ∧
      i.val * (qb + vb) + qb + vb ≤ P.tableCap ℓ * (qb + vb) := by
    have hs := StrideOmega.mul_add_le_of_lt (s := qb + vb) i.isLt
    omega
  have hdisj : ie.metaBitOff + innerMetaBits ie ≤ ie.payloadBitOff := by
    obtain ⟨a, b, -⟩ := canonical_nodeInner_bounds (w := w) (streamBase := sb) h h2 hlt u
    have hw := workTmpHdrOffOf_add_leafHdrBits_lt_forestBitOffOf P
    exact a.le.trans (((Nat.le_add_right _ _).trans hw.le).trans b)
  let e0 : InnerTableEnv := ⟨w, 0, 0, 0, P.tableCap ℓ, P.idBits ℓ, 0, 0⟩
  refine ⟨fun hi => ⟨@InnerTableMetaRep.congr ie e0 _ _ _ le_rfl rfl rfl hi.metaRep
        (hmeta_rd hi.metaRep.two_cap_le_w),
      hi.quotBits_le_w, hi.valBits_le_w,
      fun i hs => (hpay_rd (hqv i).1 hi.quotBits_le_w).trans (hi.quot_eq i hs),
      fun i hs => (hpay_rd (hqv i).2 hi.valBits_le_w).trans (by
        rw [← Nat.add_assoc]
        exact hi.val_eq i hs)⟩,
    fun ⟨hm, hqw, hvw, hq, hv⟩ =>
      ⟨@InnerTableMetaRep.congr e0 ie _ _ _ le_rfl rfl rfl hm
        (hmeta_rd hm.two_cap_le_w).symm,
       Nat.le_pow_clog Nat.one_lt_two _, Nat.le_pow_clog Nat.one_lt_two _, hqw, hvw, Or.inl hdisj,
       fun i hs => (hpay_rd (hqv i).1 hqw).symm.trans (hq i hs),
       fun i hs => by
         rw [Nat.add_assoc]
         exact (hpay_rd (hqv i).2 hvw).symm.trans (hv i hs)⟩⟩

/-- Equivalence between flat `WaitingListRep` at `(ℓ, u)` (`2 ≤ ℓ ≤ depth`) and the zero-based
`WaitingListRep` on its `.wait` slot. -/
theorem waitRep_core_iff {w fr base ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (hfr : base + totalSpaceWords h w ≤ fr)
    (wl : WaitingList ((canonicalSchedule h).idBits ℓ) ((canonicalSchedule h).idBits (ℓ - 1))
      ((canonicalSchedule h).waitCap ℓ))
    (mem : ℕ → ℕ) :
    let P := canonicalSchedule h
    WaitingListRep (nodeWaitEnv P w (canonicalTreeLayout h w base).mm.streamBase ℓ u.val) wl mem ↔
    WaitingListRep
      ⟨w, 0, 0, P.waitCap ℓ, Nat.clog 2 (P.waitCap ℓ + 1), P.idBits ℓ, P.idBits (ℓ - 1)⟩ wl
      (((nodeSpanWith h .seeds ℓ u.val .wait).get
        ((coreLayout h w base).get (ofMemStore w fr mem))).packWords w) := by
  intro P
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  let we := nodeWaitEnv P w sb ℓ u.val
  let we0 : WaitListEnv :=
    ⟨w, 0, 0, P.waitCap ℓ, Nat.clog 2 (P.waitCap ℓ + 1), P.idBits ℓ, P.idBits (ℓ - 1)⟩
  let p := nodeSpanWith h .seeds ℓ u.val .wait
  let t := p.get ((coreLayout h w base).get (ofMemStore w fr mem))
  have hrd {off k : ℕ} (hle : off + k ≤ nodeWaitSliceBits P ℓ) (hkw : k ≤ w) :
      readBitsAt 0 off k w (t.packWords w) = readBitsAt sb (we.waitBitOff + off) k w mem := by
    dsimp only [t]
    rw [readBitsAt_packWords _ hkw,
      readBits_core_span h p (nodeSpanWith_fit h (Or.inl rfl) h2 hℓ u.isLt .wait) hle hkw hfr mem]
    dsimp only [p, nodeSpanWith, we, nodeWaitEnv, waitBaseOffOf, P, sb]
    rw [show coreStreamCut h CoreRegion.wait.toFin.val =
        waitRegionOffOf (canonicalSchedule h) from rfl, ← Nat.add_assoc (waitRegionOffOf _)]
  have htr (hcw : we.cntBits ≤ w) (hkw : 2 * (we.cap + 1) * (we.idCurBits + 4) ≤ w)
      (hvw : (we.cap + 1) * we.idPrevBits ≤ w) :
      readBitsAt we0.streamBase we0.waitBitOff we0.cntBits we0.w (t.packWords w) =
        readBitsAt we.streamBase we.waitBitOff we.cntBits we.w mem ∧
      readBitsAt we0.streamBase (waitKeysOff we0) (we0.cap * (we0.idCurBits + 4)) we0.w
          (t.packWords w) =
        readBitsAt we.streamBase (waitKeysOff we) (we.cap * (we.idCurBits + 4)) we.w mem ∧
      readBitsAt we0.streamBase (waitValsOff we0) (we0.cap * we0.idPrevBits) we0.w
          (t.packWords w) =
        readBitsAt we.streamBase (waitValsOff we) (we.cap * we.idPrevBits) we.w mem := by
    have hk_le : we.cap * (we.idCurBits + 4) ≤ w :=
      (Nat.mul_le_mul_right _ (by omega : we.cap ≤ 2 * (we.cap + 1))).trans hkw
    have hv_le : we.cap * we.idPrevBits ≤ w :=
      (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hvw
    dsimp only [waitKeysOff, waitValsOff, nodeWaitSliceBits, we, we0, nodeWaitEnv] at *
    refine ⟨hrd (off := 0) (by omega) hcw, ?_, ?_⟩
    · rw [Nat.zero_add]
      exact hrd (off := Nat.clog 2 (P.waitCap ℓ + 1)) (by omega) hk_le
    · rw [Nat.zero_add]
      exact (hrd (off := Nat.clog 2 (P.waitCap ℓ + 1) + P.waitCap ℓ * (P.idBits ℓ + 4))
        (by omega) hv_le).trans
        (congrArg (fun o => readBitsAt sb o _ w mem) (Nat.add_assoc _ _ _).symm)
  change WaitingListRep we wl mem ↔ WaitingListRep we0 wl (t.packWords w)
  constructor
  · intro hw
    obtain ⟨ec, ek, ev⟩ := htr hw.cntBits_le_w hw.two_cap_keys_le_w hw.cap_vals_le_w
    exact ⟨hw.cap_lt_pow_cnt, hw.idPrev_pos, hw.cntBits_le_w, hw.two_cap_keys_le_w,
      hw.cap_vals_le_w, ec.trans hw.cnt_eq, ek.symm ▸ hw.keys_lt, ev.symm ▸ hw.vals_lt,
      fun j hj => ek.symm ▸ hw.key_lane_eq j hj, fun j hj => ev.symm ▸ hw.val_lane_eq j hj⟩
  · intro hw
    obtain ⟨ec, ek, ev⟩ := htr hw.cntBits_le_w hw.two_cap_keys_le_w hw.cap_vals_le_w
    exact ⟨hw.cap_lt_pow_cnt, hw.idPrev_pos, hw.cntBits_le_w, hw.two_cap_keys_le_w,
      hw.cap_vals_le_w, ec.symm.trans hw.cnt_eq, ek ▸ hw.keys_lt, ev ▸ hw.vals_lt,
      fun j hj => ek ▸ hw.key_lane_eq j hj, fun j hj => ev ▸ hw.val_lane_eq j hj⟩

/-- Equivalence between flat `SplitLeafRep` at leaf `u` and the zero-based `.nodeMeta`,
`.spillHdr`, and `.payload` predicates in `LeafNodeRep` under `U ≤ 2 ^ w` and `V ≤ 2 ^ w`. -/
theorem splitLeafRep_core_iff {w fr base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ fr)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (enc : Minimap.FixedEncoded (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))
      ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth *
        (canonicalSchedule h).valBound))
    (mem : ℕ → ℕ) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let r := (coreLayout h w base).get (ofMemStore w fr mem)
    let v : AddressSpaceStore NodeSlot := fun f => (nodeSpanWith h .seeds P.depth u.val f).get r
    SplitLeafRep tl.leafStageEnv tl.sp.memBits (P.quotUniv P.depth) P.valBound
      scheme u.val enc mem ↔
    Minimap.WellFormed le_rfl scheme enc ∧
    (v .nodeMeta).readBits 0 (leafSubBitsOf P) =
      enc.header.val / leafSpillRadix P ^ leafN P ∧
    (v .spillHdr).readBits 0 (leafSpillHdrBitsOf P) =
      enc.header.val % leafSpillRadix P ^ leafN P ∧
    ∀ b : Fin (leafN P),
      readLeafSlotVal 0 (b.val * Spillover.memBits (leafX P) (leafN P))
        (Spillover.memBits (leafX P) (leafN P)) w ((v .payload).packWords w) =
        (enc.slots b).val := by
  intro P tl r v
  let mSp := Spillover.memBits (leafX P) (leafN P)
  obtain ⟨hw, -, -⟩ := basic_widths_of_hU h hU
  have hsb_w : leafSubBitsOf P ≤ w := (canonicalMinimapReplaceLayout_valid h hU 0).subBits_le_w
  have hsp_w := canonical_leafSpillHdrBits_le_w h hU
  have hmSp_lt : mSp < 2 * w := by
    have hQ := two_mul_quotUniv_lt_univ h (Nat.one_le_of_lt P.two_le_depth) le_rfl
    have hQw : (canonicalSchedule h).quotUniv P.depth < 2 ^ w := by omega
    have hVw : P.valBound ≤ 2 ^ w := (canonicalSchedule_valBound h).symm ▸ hV
    refine memBits_lt_of_lt_two_pow (by omega) ?_
    rw [Nat.two_mul, Nat.pow_add]
    exact (Nat.mul_le_mul_left _ hVw).trans_lt
      (Nat.mul_lt_mul_of_pos_right hQw (Nat.two_pow_pos w))
  have hfit := nodeSpanWith_fit h (Or.inl rfl) (canonicalSchedule h).two_le_depth le_rfl u.isLt
  obtain ⟨hmoff, hmlen⟩ := nodeSpan_leaf_nodeMeta_eq h .seeds w base u
  have hsub_eq : (v .nodeMeta).readBits 0 (leafSubBitsOf P) =
      readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv u.val)
        (leafSubBitsOf P) w mem := by
    dsimp only [v, r, P]
    rw [readBits_core_span (w := w) h _ (hfit .nodeMeta) ((Nat.zero_add _).trans hmlen.symm).le
      hsb_w hfr mem, Nat.add_zero, hmoff]
  have hsp_eq : (v .spillHdr).readBits 0 (leafSpillHdrBitsOf P) =
      readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv u.val)
        (leafSpillHdrBitsOf P) w mem := by
    dsimp only [v, r, P]
    rw [readBits_core_span (w := w) h _ (hfit .spillHdr)
      (off := 0) (k := leafSpillHdrBitsOf (canonicalSchedule h))
      (by simp only [nodeSpanWith, ite_eq_right (Nat.lt_irrefl _), Nat.zero_add, le_refl])
      hsp_w hfr mem]
    simp only [nodeSpanWith, ite_eq_right (Nat.lt_irrefl _), Nat.add_zero]
    rfl
  have hvp := rootPoolVal_add_eq h
  have hprd {off k : ℕ} (hle : off + k ≤ leafN P * mSp) (hkw : k ≤ w) :
      readBitsAt 0 off k w ((v .payload).packWords w) =
        readBitsAt tl.mm.streamBase (leafSlotsBitOff tl.leafStageEnv mSp u.val + off) k w mem := by
    dsimp only [v, r, tl, P]
    rw [readBitsAt_packWords _ hkw, readBits_core_span h _ (hfit .payload) (off := off) (by
      simp only [nodeSpanWith, Nat.lt_irrefl, ↓reduceIte]
      exact hle) hkw hfr mem]
    congr 1
    simp only [nodeSpanWith, ite_eq_right (Nat.lt_irrefl _), leafSlotsBitOff,
      TreeLayout.leafStageEnv, canonicalTreeLayout, canonicalMinimapEnv, leafSlotsBaseOffOf]
    change rootPoolValOff (canonicalRootForestEnv h 0 0 (forestBitOffOf P)) + _ + _ = _
    dsimp only [mSp, P] at hvp ⊢
    omega
  have hsl_eq (b : Fin (leafN P)) :
      readLeafSlotVal 0 (b.val * mSp) mSp w ((v .payload).packWords w) =
        readLeafSlotVal tl.mm.streamBase
          (leafSlotsBitOff tl.leafStageEnv mSp u.val + b.val * mSp) mSp w mem := by
    have hb := StrideOmega.mul_add_le_of_lt (s := mSp) b.isLt
    dsimp only [readLeafSlotVal, readLeafSlot]
    split_ifs with hz hle
    · rfl
    · rw [hprd hb hle]
    · rw [hprd (off := b.val * mSp) (by omega) le_rfl,
        hprd (off := b.val * mSp + w) (k := mSp - w) (by omega) (by omega), Nat.add_assoc]
  exact ⟨fun hl => ⟨hl.wf, hsub_eq.trans hl.sub_eq, hsp_eq.trans hl.spill_eq,
      fun b => (hsl_eq b).trans (hl.slots_eq b)⟩,
    fun ⟨hwf, hs, hsp, hsl⟩ => ⟨hwf, hsub_eq.symm.trans hs, hsp_eq.symm.trans hsp,
      fun b => (hsl_eq b).symm.trans (hsl b)⟩⟩

/-! ## Section 3: Level-1 Root Forest and `rootForestPot_congr` -/

private theorem rootPoolRep_transfer (e₁ e₂ : RootPoolEnv)
    {c₁ c₂ : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {m₁ m₂ : ℕ → ℕ}
    (hn : e₁.numRoots = e₂.numRoots) (ht : e₁.tableCap1 = e₂.tableCap1)
    (hp : e₁.poolCap = e₂.poolCap) (hs : e₁.slabSize = e₂.slabSize)
    (hc : ∀ u < e₁.numRoots, c₂ u = c₁ u)
    (hd : readDirField e₂ m₂ = readDirField e₁ m₁)
    (hv : readPoolSlot e₂ m₂ = readPoolSlot e₁ m₁)
    (hr : RootPoolRep V e₁ c₁ vals m₁) :
    RootPoolRep V e₂ c₂ vals m₂ := by
  rcases e₁ with ⟨w₁, sb₁, d₁, v₁, nr, tc, pc, K, pb₁, vb₁⟩
  rcases e₂ with ⟨w₂, sb₂, d₂, v₂, nr', tc', pc', K', pb₂, vb₂⟩
  dsimp only at hn ht hp hs hc
  subst hn ht hp hs
  have hsum : ∑ u ∈ Finset.range nr, c₂ u = ∑ u ∈ Finset.range nr, c₁ u :=
    Finset.sum_congr rfl fun u hu => hc u (Finset.mem_range.mp hu)
  refine ⟨hsum.symm ▸ hr.sum_le, ?_, fun u hu => ?_, fun u hu j hj => ?_,
    fun s hs' => ?_, fun u hu ord hord => ?_, fun t ht' => ?_⟩
  · rw [hd, hsum]
    exact hr.st_eq
  · rw [hd, hc u hu]
    exact hr.root_bounds u hu
  · dsimp only
    rw [hd] at hj ⊢
    rw [hv]
    exact hr.slab_fwd u hu j hj
  · dsimp only
    rw [hd] at hs' ⊢
    exact hr.slab_bwd s hs'
  · dsimp only
    rw [hd, hc u hu] at hord
    rw [hd, hv]
    exact hr.tail_fwd u hu ord hord
  · dsimp only
    rw [hd] at ht' ⊢
    obtain ⟨hu, hord, heq⟩ := hr.tail_bwd t ht'
    exact ⟨hu, (hc _ hu).symm ▸ hord, heq⟩

private theorem sharedRootPoolRep_core_iff {w fr base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ fr)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) :
    let r := (coreLayout h w base).get (ofMemStore w fr mem)
    RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals mem ↔
    SharedRootPoolRep h w cnts vals (r .rootPoolDir) ((rootPoolValSpan h).get r) := by
  intro r
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  let fe := canonicalRootForestEnv h w 0 (forestBitOffOf P)
  let fe0 := canonicalRootForestEnv h w 0 0
  let dirLen := rootPoolDirFieldsOf fe0 * fe0.ptrBits
  let pb := AddressSpace.prependBank
    (fun i : Fin dirLen => (r .rootPoolDir).toBits.mem i.val) ((rootPoolValSpan h).get r).toBits
  let e0 : RootPoolEnv := { rootPoolEnv fe0 with dirBitOff := 0, valPoolBitOff := dirLen }
  let em := rootPoolEnv fe
  let ef := rootPoolEnv (canonicalTreeLayout h w base).fe
  let mm := (AddressSpace.prependBank (fun _ : Fin (rootPoolOff fe) => 0) pb.toBits).packWords w
  let ms : ℕ → ℕ := fun a => mem (sb + a)
  obtain ⟨-, -, hpb⟩ := basic_widths_of_hU h hU
  have hvb : fe.valBits ≤ w := Nat.clog_le_of_le_pow ((canonicalSchedule_valBound h).symm ▸ hV)
  have hd_0m : readDirField em mm = readDirField e0 (pb.packWords w) := funext fun idx => by
    change readBitsAt 0 (rootPoolOff fe + idx * fe.ptrBits) fe.ptrBits w mm =
      readBitsAt 0 (0 + idx * fe.ptrBits) fe.ptrBits w (pb.packWords w)
    dsimp only [mm]
    rw [readBitsAt_prepend_zero pb (Nat.le_add_right _ _) (k := fe.ptrBits) hpb,
      Nat.add_sub_cancel_left, Nat.zero_add, readBitsAt_packWords pb (k := fe.ptrBits) hpb]
  have hv_0m : readPoolSlot em mm = readPoolSlot e0 (pb.packWords w) := funext fun p => by
    change readBitsAt 0 (rootPoolOff fe + dirLen + p * fe.valBits) fe.valBits w mm =
      readBitsAt 0 (dirLen + p * fe.valBits) fe.valBits w (pb.packWords w)
    dsimp only [mm]
    rw [Nat.add_assoc (rootPoolOff fe), readBitsAt_prepend_zero pb (Nat.le_add_right _ _) hvb,
      Nat.add_sub_cancel_left, readBitsAt_packWords pb hvb]
  have hd_ms : readDirField em ms = readDirField ef mem := funext fun _ => readBitsAt_shift_base ..
  have hv_ms : readPoolSlot em ms = readPoolSlot ef mem := funext fun _ => readBitsAt_shift_base ..
  have hK1 : 1 ≤ fe.slabSize := Nat.pow_pos (Nat.clog_pos Nat.one_lt_two (by omega : 1 < P.cap + 2))
  obtain ⟨hpre_l, hpre_r⟩ :=
    readBits_prepend_toBits (r .rootPoolDir) ((rootPoolValSpan h).get r) dirLen
  have hdir (idx : ℕ) (hi : idx < poolDirFields em) :
      readDirField em mm idx = readDirField em ms idx := by
    have hsl := StrideOmega.mul_add_le_of_lt (s := fe.ptrBits)
      (show idx < rootPoolDirFieldsOf fe0 from hi.trans_eq (poolDirFields_rootPoolEnv hK1))
    refine (congrFun hd_0m idx).trans <|
      ((readBitsAt_packWords pb (off := 0 + idx * fe.ptrBits) (k := fe.ptrBits) hpb).trans ?_).trans
        (readBitsAt_shift_base sb _ _ w mem).symm
    rw [Nat.zero_add]
    exact (hpre_l hsl).trans (readBits_core_stream h (r := .rootPoolDir) (off := idx * fe.ptrBits)
      hpb ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left hsl _)) hfr mem)
  have hval (p : ℕ) (hp : p < em.poolCap) :
      readPoolSlot em mm p = readPoolSlot em ms p := by
    have hsl := StrideOmega.mul_add_le_of_lt (s := fe.valBits) hp
    obtain ⟨-, h1, h2⟩ := valStore_subregion_le h
    refine (congrFun hv_0m p).trans <|
      ((readBitsAt_packWords pb (off := dirLen + p * fe.valBits) hvb).trans
        ((hpre_r (Nat.le_add_right dirLen (p * fe.valBits))).trans ?_)).trans
        (readBitsAt_shift_base sb _ _ w mem).symm
    rw [Nat.add_sub_cancel_left]
    exact readBits_core_span h (rootPoolValSpan h)
      ((rootPoolVal_add_eq h).le.trans (h1.trans h2)) hsl hvb hfr mem
  exact ⟨fun hr => rootPoolRep_transfer em e0 rfl rfl rfl rfl (fun _ _ => rfl) hd_0m.symm hv_0m.symm
      ((rootPoolRep_transfer ef em rfl rfl rfl rfl (fun _ _ => rfl) hd_ms hv_ms hr).congr
        hdir hval),
    fun hr => rootPoolRep_transfer em ef rfl rfl rfl rfl (fun _ _ => rfl) hd_ms.symm hv_ms.symm
      ((rootPoolRep_transfer e0 em rfl rfl rfl rfl (fun _ _ => rfl) hd_0m hv_0m hr).congr
        (fun i hi => (hdir i hi).symm) (fun p hp => (hval p hp).symm))⟩

private theorem extractBTreeSlice_core_eq {w fr base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ fr) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (mem : ℕ → ℕ) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    extractBTreeSlice (rootBTreeEnv P w 0 0) (rootBTreeNSlice P)
      (((rootSpanWith h .seeds u₁.val .btree).get
        ((coreLayout h w base).get (ofMemStore w fr mem))).packWords w) =
    extractBTreeSlice (rootSliceEnv fe u₁.val) fe.nSlice mem := by
  intro P fe
  let fe0 := canonicalRootForestEnv h 0 0 0
  let e0 := rootBTreeEnv P w 0 0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hnm_w, h2k_w, h2v_w⟩ := canonical_rootBTree_bounds h hU
  have hvl_w : e0.valLaneBits ≤ w := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h2v_w
  have hk_w : btreeKeysBits e0 ≤ w :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ Nat.two_pos)).trans h2k_w
  have hv_w : btreeValsBits e0 ≤ w := (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans h2v_w
  obtain ⟨hs_sl, -, -, -⟩ :=
    rootOff_shift h w (canonicalTreeLayout h w base).mm.streamBase (forestBitOffOf P)
  have hnb : oneSliceBits fe0 = 2 * e0.valLaneBits + rootBTreeNSlice P * btreeNodeBits e0 := rfl
  have hrd (off k : ℕ) (hle : off + k ≤ oneSliceBits fe0) (hkw : k ≤ w) :
      readBitsAt 0 off k w (((rootSpanWith h .seeds u₁.val .btree).get
          ((coreLayout h w base).get (ofMemStore w fr mem))).packWords w) =
        readBitsAt fe.streamBase (rootSliceOff fe u₁.val + off) k w mem := by
    rw [readBitsAt_packWords _ hkw, readBits_core_span h (rootSpanWith h .seeds u₁.val .btree)
      (rootSpanWith_fit h (Or.inl rfl) u₁.isLt .btree) hle hkw hfr mem]
    dsimp only [rootSpanWith, rootSliceOff, fe, P, canonicalTreeLayout,
      canonicalMinimapEnv] at hs_sl ⊢
    rw [hs_sl]
    simp only [Nat.add_assoc]
    rfl
  refine SuccinctWhp.BTreeSlice.ext (hrd 0 e0.valLaneBits (by omega) hvl_w) ?_ fun v => ?_
  · dsimp only [extractBTreeSlice, rootBTreeEnv]
    rw [Nat.zero_add]
    exact hrd e0.valLaneBits e0.valLaneBits (by omega) hvl_w
  · dsimp only [extractBTreeSlice]
    change (if v < rootBTreeNSlice P then _ else _) = if v < rootBTreeNSlice P then _ else _
    split_ifs with hv
    · have hm := StrideOmega.mul_add_le_of_lt (s := btreeNodeBits e0) hv
      have hnb' : btreeNodeBits e0 = e0.nodeMetaBits + btreeKeysBits e0 + btreeValsBits e0 := rfl
      have hnm : e0.nodeMetaBits ≤ w := hnm_w
      dsimp only [extractBTreeNode, btreeNodeValsOff, btreeNodeKeysOff, btreeNodeOff]
      rw [show (rootBTreeEnv P w 0 0).sliceBitOff = 0 from rfl]
      congr 1 <;> simp only [Nat.zero_add, Nat.add_assoc]
      · exact hrd (2 * e0.valLaneBits + v * btreeNodeBits e0) e0.nodeMetaBits (by omega) hnm
      · exact hrd (2 * e0.valLaneBits + (v * btreeNodeBits e0 + e0.nodeMetaBits))
          (btreeKeysBits e0) (by omega) hk_w
      · exact hrd (2 * e0.valLaneBits + (v * btreeNodeBits e0 + (e0.nodeMetaBits +
          btreeKeysBits e0))) (btreeValsBits e0) (by omega) hv_w
    · rfl

private theorem rootArr_core_eq {w fr base a0 a1 m width i : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hfr : base + totalSpaceWords h w ≤ fr)
    (u : Fin ((canonicalSchedule h).numNodes 1)) (f : RootSlot) (mem : ℕ → ℕ)
    (hsp : rootSpanWith h .seeds u.val f = ⟨.rootMeta, a0 + u.val * (m * width), m * width⟩)
    (ha : a1 = forestBitOffOf (canonicalSchedule h) + a0) (hw : width ≤ w) (hi : i < m) :
    ((rootSpanWith h .seeds u.val f).get
        ((coreLayout h w base).get (ofMemStore w fr mem))).readBits (i * width) width =
      readBitsAt (canonicalTreeLayout h w base).fe.streamBase
        (a1 + (u.val * m + i) * width) width w mem := by
  have hfit := rootSpanWith_fit h (Or.inl rfl) u.isLt f
  dsimp only at hfit
  rw [hsp] at hfit ⊢
  rw [readBits_core_span h _ hfit (StrideOmega.mul_add_le_of_lt hi) hw hfr mem,
    ha, Nat.add_mul, Nat.mul_assoc]
  dsimp only
  simp only [Nat.add_assoc]
  rfl

private theorem rootNodeRep_core_iff {w fr base tc : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ fr) (u : Fin ((canonicalSchedule h).numNodes 1))
    (rn : (canonicalSchedule h).RootNode) (row : ℕ → ℕ) (mem : ℕ → ℕ)
    (hseed : rn.seed = extractNodeSeed (canonicalSchedule h) 1 0 0 (canonicalSchedule h).cap w
      (((rootSpanWith h .seeds u.val .seed).get
        ((coreLayout h w base).get (ofMemStore w fr mem))).packWords w)) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    let r := (coreLayout h w base).get (ofMemStore w fr mem)
    RootNodeRep P w rn tc (fun f => (rootSpanWith h .seeds u.val f).get r) row ↔
    readRootCount fe mem u.val = tc ∧ tc ≤ P.tableCap 1 ∧
    readRootInsCount fe mem u.val ≤ 2 * P.tableCap 1 ∧
    (∀ i < tc, readRootQuot fe mem u.val i < P.quotUniv 1) ∧
    (∀ i < tc, ∀ j < tc, readRootKey fe mem u.val i = readRootKey fe mem u.val j → i = j) ∧
    ValidRootSlice P (readRootInsCount fe mem u.val)
      (extractBTreeSlice (rootSliceEnv fe u.val) fe.nSlice mem) (rootMapPrefix fe mem u.val tc) ∧
    (∀ k : Fin (2 ^ P.idBits 1),
      (rn.table.query k).map (fun qv => (qv.1.val, qv.2.val)) =
        (rootMapPrefix fe mem u.val tc k.val).map fun idx =>
          (readRootQuot fe mem u.val idx, row idx)) := by
  intro P fe r
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hnm_w, -, -⟩ := canonical_rootBTree_bounds h hU
  have hfp_w : P.idBits 1 ≤ w := (Nat.le_add_right _ 8).trans hnm_w
  have hq1_w : Nat.clog 2 ((canonicalSchedule h).quotUniv 1) ≤ w := by
    have hq := two_mul_quotUniv_lt_univ h le_rfl (Nat.one_le_of_lt P.two_le_depth)
    exact Nat.clog_le_of_le_pow (by omega)
  obtain ⟨-, hs_k, hs_q, -⟩ := rootOff_shift h w fe.streamBase (forestBitOffOf P)
  obtain ⟨-, -, hpb⟩ := basic_widths_of_hU h hU
  have hhdr {i : ℕ} (hi : i < 2) := rootArr_core_eq (a0 := 0) (m := 2) (width := ptrBitsOf P) h
    hfr u .hdr mem (congrArg (BitSpan.mk CoreRegion.rootMeta · _) (Nat.zero_add _).symm) rfl hpb hi
  obtain ⟨hcnt, hins⟩ := And.intro (hhdr Nat.two_pos) (hhdr Nat.one_lt_two)
  rw [Nat.zero_mul, Nat.mul_comm u.val 2] at hcnt
  rw [Nat.one_mul, Nat.mul_comm u.val 2] at hins
  change _ = readRootInsCount fe mem u.val at hins
  have hkey {i : ℕ} (hi : i < P.tableCap 1) :
      ((rootSpanWith h .seeds u.val .keys).get r).readBits (i * P.idBits 1) (P.idBits 1) =
        readRootKey fe mem u.val i := rootArr_core_eq h hfr u .keys mem rfl hs_k hfp_w hi
  have hquot {i : ℕ} (hi : i < P.tableCap 1) :
      ((rootSpanWith h .seeds u.val .quots).get r).readBits
        (i * Nat.clog 2 (P.quotUniv 1)) (Nat.clog 2 (P.quotUniv 1)) =
        readRootQuot fe mem u.val i := rootArr_core_eq h hfr u .quots mem rfl hs_q hq1_w hi
  have hmap (htc : tc ≤ P.tableCap 1) :
      (fun k => (List.range tc).find? fun idx =>
        ((rootSpanWith h .seeds u.val .keys).get r).readBits (idx * P.idBits 1) (P.idBits 1) == k) =
      rootMapPrefix fe mem u.val tc :=
    funext fun _ => List.find?_congr rfl fun idx hm => by
      rw [hkey ((List.mem_range.mp hm).trans_le htc)]
  have hqmap (htc : tc ≤ P.tableCap 1) (k : ℕ) :
      ((List.range tc).find? fun idx =>
        ((rootSpanWith h .seeds u.val .keys).get r).readBits
          (idx * P.idBits 1) (P.idBits 1) == k).map (fun idx =>
        (((rootSpanWith h .seeds u.val .quots).get r).readBits
          (idx * Nat.clog 2 (P.quotUniv 1)) (Nat.clog 2 (P.quotUniv 1)), row idx)) =
      (rootMapPrefix fe mem u.val tc k).map fun idx =>
        (readRootQuot fe mem u.val idx, row idx) := by
    rw [congrFun (hmap htc) k]
    cases hf : rootMapPrefix fe mem u.val tc k with
    | none => rfl
    | some idx => simp only [Option.map_some, hquot ((of_rootMapPrefix_eq_some hf).1.trans_le htc)]
  have hbt := extractBTreeSlice_core_eq h hU hfr u mem
  dsimp only [r, P, fe] at hcnt hins hbt hkey hquot hmap hqmap ⊢
  refine ⟨fun hn => ⟨hcnt.symm.trans hn.count_eq, hn.count_le, hins ▸ hn.insCount_le,
      fun i hi => hquot (hi.trans_le hn.count_le) ▸ hn.quot_lt i hi,
      fun i hi j hj he => hn.key_inj i hi j hj
        ((hkey (hi.trans_le hn.count_le)).trans (he.trans (hkey (hj.trans_le hn.count_le)).symm)),
      hmap hn.count_le ▸ hbt ▸ hins ▸ hn.slice_valid,
      fun k => (hn.query_eq k).trans (hqmap hn.count_le k.val)⟩,
    fun ⟨hc, htc, hi, hq, hki, hsl, hqe⟩ =>
      ⟨hseed, hcnt.trans hc, htc, hins.le.trans hi,
       fun i hlt => (hquot (hlt.trans_le htc)).le.trans_lt (hq i hlt),
       fun i hi' j hj' he => hki i hi' j hj'
         ((hkey (hi'.trans_le htc)).symm.trans (he.trans (hkey (hj'.trans_le htc)))),
       by simp only [hins, hbt, hmap htc]
          exact hsl,
       fun k => (hqe k).trans (hqmap htc k.val).symm⟩⟩

/-- Equivalence between flat `RootStorageRep` and `SharedRootPoolRep` plus per-root `RootNodeRep`
on `coreLayout`, given that each root's `.seed` slot already encodes `(roots u₁).seed`. -/
theorem rootStorageRep_core_iff {w fr base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ fr)
    (roots : Fin ((canonicalSchedule h).numNodes 1) → (canonicalSchedule h).RootNode)
    (mem : ℕ → ℕ)
    (hseeds : ∀ u₁ : Fin ((canonicalSchedule h).numNodes 1),
      (roots u₁).seed = extractNodeSeed (canonicalSchedule h) 1 0 0
        (canonicalSchedule h).cap w
        (((rootSpanWith h .seeds u₁.val .seed).get
          ((coreLayout h w base).get (ofMemStore w fr mem))).packWords w)) :
    let P := canonicalSchedule h
    let r := (coreLayout h w base).get (ofMemStore w fr mem)
    RootStorageRep h (canonicalTreeLayout h w base).fe (fun u₁ => (roots u₁).table) mem ↔
    ∃ (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
      SharedRootPoolRep h w cnts vals (r .rootPoolDir) ((rootPoolValSpan h).get r) ∧
      ∀ u₁ : Fin (P.numNodes 1),
        RootNodeRep P w (roots u₁) (cnts u₁.val)
          (fun f => (rootSpanWith h .seeds u₁.val f).get r) (vals u₁.val) := by
  intro P r
  let fe := (canonicalTreeLayout h w base).fe
  constructor
  · rintro ⟨vals, hcore, hq⟩
    refine ⟨rootCountsOf fe mem, vals,
      (sharedRootPoolRep_core_iff h hU hV hfr _ vals mem).mp hcore.pool, fun u => ?_⟩
    have hrc : rootCountsOf fe mem u.val = readRootCount fe mem u.val := ite_eq_left u.isLt
    rw [hrc]
    exact (rootNodeRep_core_iff h hU hfr u (roots u) (vals u.val) mem (hseeds u)).mpr
      ⟨rfl, rootCount_le_tc hcore u.isLt, hcore.insCount_le u.val u.isLt,
       hcore.quot_lt u.val u.isLt, hcore.key_inj u.val u.isLt,
       hcore.slice_valid u.val u.isLt, hq u⟩
  · rintro ⟨cnts, vals, hpool, hnd⟩
    have hall (u : Fin (P.numNodes 1)) :=
      (rootNodeRep_core_iff h hU hfr u (roots u) (vals u.val) mem (hseeds u)).mp (hnd u)
    have hpool' := rootPoolRep_transfer (rootPoolEnv fe) (rootPoolEnv fe)
      (c₁ := cnts) (c₂ := rootCountsOf fe mem) rfl rfl rfl rfl
      (fun u hu => (ite_eq_left (show u < fe.numRoots from hu)).trans (hall ⟨u, hu⟩).1) rfl rfl
      ((sharedRootPoolRep_core_iff h hU hV hfr cnts vals mem).mpr hpool)
    refine ⟨vals, ⟨rfl, hpool', fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩,
      fun u => ?_⟩
    · obtain ⟨-, -, hi, -⟩ := hall ⟨u, hu⟩
      exact hi
    · obtain ⟨hc, -, -, hq, -⟩ := hall ⟨u, hu⟩
      exact hc.symm ▸ hq
    · obtain ⟨hc, -, -, -, hki, -⟩ := hall ⟨u, hu⟩
      exact hc.symm ▸ hki
    · obtain ⟨hc, -, -, -, -, hsl, -⟩ := hall ⟨u, hu⟩
      rwa [← hc] at hsl
    · obtain ⟨hc, -, -, -, -, -, hqe⟩ := hall u
      rwa [← hc] at hqe

/-- `rootForestPot` depends only on the flattened `toBits` views of the projected
`CoreRegion.rootMeta` and `CoreRegion.rootPoolDir` ports under `U ≤ 2 ^ w` (no `V ≤ 2 ^ w` or
`Memory.WellFormed` required). -/
theorem rootForestPot_congr {w fr base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ fr) {mem mem' : ℕ → ℕ}
    (hmeta : ((coreLayout h w base).get (ofMemStore w fr mem') .rootMeta).toBits =
      ((coreLayout h w base).get (ofMemStore w fr mem) .rootMeta).toBits)
    (hdir : ((coreLayout h w base).get (ofMemStore w fr mem') .rootPoolDir).toBits =
      ((coreLayout h w base).get (ofMemStore w fr mem) .rootPoolDir).toBits) :
    rootForestPot (canonicalTreeLayout h w base).fe mem' =
      rootForestPot (canonicalTreeLayout h w base).fe mem := by
  let fe := (canonicalTreeLayout h w base).fe
  obtain ⟨-, -, hpb⟩ := basic_widths_of_hU h hU
  obtain ⟨-, h12, h23, h34, -⟩ := rootOff_le fe
  have hrd {rg : CoreRegion}
      (htb : ((coreLayout h w base).get (ofMemStore w fr mem') rg).toBits =
        ((coreLayout h w base).get (ofMemStore w fr mem) rg).toBits)
      (off : ℕ) (hlo : coreStreamCut h rg.toFin.val ≤ off)
      (hhi : off + fe.ptrBits ≤ coreStreamCut h (rg.toFin.val + 1)) :
      readBitsAt fe.streamBase off fe.ptrBits fe.w mem' =
        readBitsAt fe.streamBase off fe.ptrBits fe.w mem := by
    have hr := readBits_core_stream h (r := rg) (off := off - coreStreamCut h rg.toFin.val)
      (k := fe.ptrBits) hpb (by omega) hfr
    rw [← Nat.add_sub_of_le hlo]
    refine (hr mem').symm.trans (Eq.trans ?_ (hr mem))
    dsimp only [AddressSpace.readBits]
    rw [htb]
  exact rootForestPot_eq_of_hdr_dir (fun off ha hb => hrd hmeta off ha
    (hb.trans (h12.trans (h23.trans h34)))) (hrd hdir)

/-! ## Section 4: Static Tables, `Sub3SubtreeMatches` Adapters, and `treeMemRep_iff_treeStoreRep` -/

private theorem sub3Matches_of_base {P : TreeSchedule} {n_clmul w sb₁ sb₂ lsb M : ℕ}
    {st : P.TreeState} {u₃ : Fin (P.numNodes 3)}
    (hm : Sub3SubtreeMatches P n_clmul w sb₁ lsb st u₃ M) :
    Sub3SubtreeMatches P n_clmul w sb₂ lsb st u₃ M := by
  obtain ⟨hlen, hM, hbody⟩ := hm
  rw [← readBitsAt_zero_const (sb := sb₂) hlen hM]
  refine sub3SubtreeMatches_of_slice (baseOff := 0) hlen fun j h3j hjd v_rel hv_rel => ?_
  obtain ⟨hs, hmeta⟩ := hbody 0 (fun _ => M) (readBitsAt_zero_const hlen hM) j h3j hjd v_rel hv_rel
  have hrel := sub3RelOff_add_node_le_total P lsb h3j hjd hv_rel
  refine ⟨hs.trans (by
    simp only [Nat.add_assoc]
    exact (extractNodeSeed_congr_of_slice (base₁ := sb₂) (base₂ := sb₁)
      (off₁ := 0) (off₂ := 0) (mem₁ := fun _ => M) (mem₂ := fun _ => M) hlen
      ((Nat.add_le_add_left (Nat.le_add_right _ _) _).trans hrel) rfl).symm), ?_⟩
  split_ifs at hmeta ⊢ with hj_lt
  · let mkEnv (sb : ℕ) : InnerTableEnv :=
      ⟨w, sb, 0 + sub3RelOff P lsb j + v_rel * sub3NodeBits P lsb j + P.nodeHashSeedBits j,
        0, P.tableCap j, P.idBits j, 0, 0⟩
    exact @InnerTableMetaRep.congr (mkEnv sb₁) (mkEnv sb₂) _ (fun _ => M) (fun _ => M)
      le_rfl rfl rfl hmeta rfl
  · exact hmeta

private theorem dfsTabRep_congr_base {P : TreeSchedule} {w sb₁ cb₁ scb₁ sb₂ cb₂ scb₂ : ℕ}
    {m₁ m₂ : ℕ → ℕ}
    (hrd : ∀ (_ : 3 ≤ P.depth) (M : ℕ), M < 2 ^ sub3TotalBits P (leafSubBitsOf P) →
      ∀ id3 : Fin (2 ^ P.idBits 3),
        let eb := Nat.clog 2 (P.cap + P.depth + 2) + P.idBits 3
        readBitsAt sb₂ (dfsTabOffOf P + ((M <<< P.idBits 3) + id3.val) * eb) eb w m₂ =
          readBitsAt sb₁ (dfsTabOffOf P + ((M <<< P.idBits 3) + id3.val) * eb) eb w m₁) :
    let mm := canonicalMinimapEnv P w 0
    let mk (sb cb scb : ℕ) := mkCanonicalDfsEnv P w sb cb scb P.cap (descBaseOffOf P)
      (descFieldBits P) (sub3BaseOffOf P) (dfsScratchOffOf P) (dfsTabOffOf P)
      (leafSubBitsOf P) mm.subTabOff mm.subEntryBits
    DfsLookupTabRep P (mk sb₁ cb₁ scb₁) P.cap m₁ →
      DfsLookupTabRep P (mk sb₂ cb₂ scb₂) P.cap m₂ := by
  intro mm mk hrep h3
  obtain ⟨heq, hlen, hent⟩ := hrep h3
  refine ⟨heq, hlen, fun M hM id3 => ?_⟩
  obtain ⟨hw, ht, hspec⟩ := hent M hM id3
  dsimp only [mk, mkCanonicalDfsEnv, mkCanonicalScalars]
  rw [hrd h3 M hM id3]
  exact ⟨hw, ht, fun st u₃ q₃ hsm => hspec st u₃ q₃ (sub3Matches_of_base hsm)⟩

private theorem minimapTransRep_congr_w {P : TreeSchedule} {w sb₁ sb₂ : ℕ}
    {scheme : DynamicMatching.Scheme (leafU P) (leafN P)} {m₁ m₂ : ℕ → ℕ}
    (heq : ∀ off k, k ≤ w →
      mmLookupEndOff (canonicalMinimapEnv P 0 0) ≤ off → off + k ≤ chooseTabOffOf P →
      readBitsAt sb₂ off k w m₂ = readBitsAt sb₁ off k w m₁)
    (htr : MinimapTransRep (canonicalMinimapEnv P w sb₁) (canonicalMinimapReplaceLayout P)
      scheme m₁) :
    MinimapTransRep (canonicalMinimapEnv P w sb₂) (canonicalMinimapReplaceLayout P)
      scheme m₂ := by
  have hsh (sb : ℕ) (m : ℕ → ℕ) :
      MinimapTransRep (canonicalMinimapEnv P w 0) (canonicalMinimapReplaceLayout P) scheme
        (fun a => m (sb + a)) ↔
      MinimapTransRep (canonicalMinimapEnv P w sb) (canonicalMinimapReplaceLayout P) scheme m := by
    have hrs (off k : ℕ) := readBitsAt_shift_base sb off k w m
    constructor <;> rintro ⟨⟨h1, h2, h3, -, -, -⟩, hp, hte⟩ <;>
      refine ⟨⟨h1, h2, h3, rfl, rfl, rfl⟩, hp, ?_⟩ <;>
      dsimp only [canonicalMinimapEnv] at hte ⊢ <;> simp only [hrs] at hte ⊢ <;> exact hte
  exact (hsh sb₂ m₂).mp (((hsh sb₁ m₁).mpr htr).congr fun off k hk ha hb =>
    (readBitsAt_shift_base sb₂ off k w m₂).trans
      ((heq off k hk ha hb).trans (readBitsAt_shift_base sb₁ off k w m₁).symm))

private theorem extractPerm_shift_base (sb bo eb w m : ℕ) (mem : ℕ → ℕ) :
    extractPerm 0 bo eb w m (fun a => mem (sb + a)) = extractPerm sb bo eb w m mem := by
  by_cases hex : ∃ σ, IsPermSlice sb bo eb w m σ mem
  · obtain ⟨σ, hσ⟩ := hex
    rw [extractPerm_of_isPermSlice hσ]
    exact extractPerm_of_isPermSlice fun k => (readBitsAt_shift_base sb _ _ w mem).trans (hσ k)
  · rw [extractPerm, extractPerm, dite_eq_right hex, dite_eq_right]
    exact fun ⟨σ, hσ⟩ => hex ⟨σ, fun k => (readBitsAt_shift_base sb _ _ w mem).symm.trans (hσ k)⟩

private theorem tabs_prefix_congr_w {w sb₁ sb₂ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {m₁ m₂ : ℕ → ℕ}
    (heq : ∀ off k, k ≤ w → schemeBitOffOf (canonicalSchedule h) ≤ off →
      off + k ≤ elemTabOffOf (canonicalSchedule h) →
      readBitsAt sb₂ off k w m₂ = readBitsAt sb₁ off k w m₁) :
    let P := canonicalSchedule h
    let rl := canonicalMinimapReplaceLayout P
    (extractScheme sb₁ (schemeBitOffOf P) (schemeElemBitsOf P) w (leafU P) (leafN P) m₁ = scheme ∧
      MinimapTablesRep (canonicalMinimapEnv P w sb₁) (leafX P) scheme m₁ ∧
      MinimapTransRep (canonicalMinimapEnv P w sb₁) rl scheme m₁ ∧
      ChooseTabRep (canonicalMinimapEnv P w sb₁) rl (chooseTabOffOf P) m₁) →
    (extractScheme sb₂ (schemeBitOffOf P) (schemeElemBitsOf P) w (leafU P) (leafN P) m₂ = scheme ∧
      MinimapTablesRep (canonicalMinimapEnv P w sb₂) (leafX P) scheme m₂ ∧
      MinimapTransRep (canonicalMinimapEnv P w sb₂) rl scheme m₂ ∧
      ChooseTabRep (canonicalMinimapEnv P w sb₂) rl (chooseTabOffOf P) m₂) := by
  intro P rl ⟨a1, a2, a3, a4⟩
  let e0 := canonicalMinimapEnv P 0 0
  have hord : schemeBitOffOf P ≤ mmTabBitOffOf P ∧ mmTabBitOffOf P ≤ mmLookupEndOff e0 ∧
      mmLookupEndOff e0 ≤ chooseTabOffOf P ∧ chooseTabOffOf P ≤ elemTabOffOf P := by
    dsimp only [elemTabOffOf, chooseTabOffOf, mmTablesEndOff, mmRelocOff, mmTransMetaOff,
      mmLookupEndOff, mmSubTabOff, mmTabBitOffOf, e0, canonicalMinimapEnv,
      canonicalMinimapReplaceLayout]
    omega
  obtain ⟨c0, c1, c2, c3⟩ := hord
  change ∀ off k, k ≤ w → schemeBitOffOf P ≤ off → off + k ≤ elemTabOffOf P → _ at heq
  have hmv := canonicalMinimapEnv_valid h hU sb₂
  have hrv := canonicalMinimapReplaceLayout_valid h hU 0
  have hse_w : schemeElemBitsOf P ≤ w := by
    have h2 := (two_mul_two_pow_idBits_lt_univ h (Nat.one_le_of_lt P.two_le_depth) le_rfl).trans_le
      hU
    rw [← Nat.pow_succ'] at h2
    exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp h2).le
  refine ⟨Eq.trans (funext fun a => ?_) a1,
    ⟨hmv, fun i hi => Eq.trans ?_ (a2.powK_eq i hi),
      fun si u => Eq.trans ?_ (a2.subTab_eq si u)⟩,
    minimapTransRep_congr_w (fun _ _ hk ha hb => heq _ _ hk ((c0.trans c1).trans ha) (hb.trans c3))
      a3,
    ⟨fun m hm j hj => Eq.trans ?_ (a4.choose_eq m hm j hj)⟩⟩
  · dsimp only [extractScheme]
    rw [← extractPerm_shift_base sb₂, ← extractPerm_shift_base sb₁]
    refine extractPerm_congr fun k => ?_
    have hk := StrideOmega.mul_add_le_of_lt (s := schemeElemBitsOf P) k.isLt
    have ha := StrideOmega.mul_add_le_of_lt
      (s := (leafU P + leafN P) * schemeElemBitsOf P) a.isLt
    rw [readBitsAt_shift_base sb₂ _ _ w m₂, readBitsAt_shift_base sb₁ _ _ w m₁]
    exact heq _ (schemeElemBitsOf P) hse_w (by omega) (by
      dsimp only [mmTabBitOffOf] at c1
      omega)
  · have hs := StrideOmega.mul_add_le_of_lt (s := leafHdrBits P)
      (show i < leafN P + 1 from Nat.lt_succ_of_le hi)
    exact heq _ (leafHdrBits P) hmv.hdrBits_le_w (by
      dsimp only [canonicalMinimapEnv]
      omega) (by
      dsimp only [mmLookupEndOff, mmSubTabOff, e0, canonicalMinimapEnv] at c2 ⊢
      omega)
  · have hs := StrideOmega.mul_add_le_of_lt (s := leafSubEntryBitsOf P)
      (mul_add_lt_mul_bound si.isLt u.isLt)
    exact heq _ (leafSubEntryBitsOf P) hmv.subEntryBits_le_w (by
      dsimp only [canonicalMinimapEnv]
      omega) (by
      dsimp only [mmLookupEndOff, mmSubTabOff, e0, canonicalMinimapEnv] at c2 hs ⊢
      omega)
  · have hs := StrideOmega.mul_add_le_of_lt (s := leafSubBitsOf P)
      (mul_add_lt_mul_bound (show m < leafU P + 1 from Nat.lt_succ_of_le hm)
        (show j < leafN P + 1 from Nat.lt_succ_of_le hj))
    exact heq _ (leafSubBitsOf P) hrv.subBits_le_w (by omega) (by
      dsimp only [elemTabOffOf, rl, canonicalMinimapReplaceLayout, canonicalMinimapEnv]
      omega)

private theorem staticTabsRep_core_iff {w fr base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ fr)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (mem : ℕ → ℕ) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    (extractScheme tl.mm.streamBase tl.dl.schemeBitOff tl.dl.schemeElemBits w
        (2 ^ P.idBits P.depth) (P.nLow P.depth) mem = scheme ∧
      MinimapTablesRep tl.mm (leafX P) scheme mem ∧
      MinimapTransRep tl.mm tl.mmRep scheme mem ∧
      ChooseTabRep tl.mm tl.mmRep (chooseTabOffOf P) mem ∧
      LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
        tl.dfs.descFieldBits w P.cap mem ∧
      DfsLookupTabRep P tl.dfs P.cap mem) ↔
    StaticTabsRep P w scheme ((coreLayout h w base).get (ofMemStore w fr mem) .tabs) := by
  intro P tl
  let sb := tl.mm.streamBase
  let tabs := (coreLayout h w base).get (ofMemStore w fr mem) .tabs
  let tm := (AddressSpace.prependBank (fun _ : Fin (schemeBitOffOf P) => 0) tabs.toBits).packWords w
  have hrd {off k : ℕ} (hkw : k ≤ w) (hlo : schemeBitOffOf P ≤ off)
      (hhi : off + k ≤ seedRegionOffOf P) :
      readBitsAt 0 off k w tm = readBitsAt sb off k w mem := by
    dsimp only [tm, tabs]
    rw [readBitsAt_prepend_zero _ hlo hkw,
      readBits_core_stream h (r := .tabs) (off := off - schemeBitOffOf P) hkw (by
        change schemeBitOffOf P + (off - schemeBitOffOf P) + k ≤ seedRegionOffOf P
        omega) hfr mem]
    change readBitsAt sb (schemeBitOffOf P + (off - schemeBitOffOf P)) k w mem = _
    rw [Nat.add_sub_of_le hlo]
  obtain ⟨hd_lo, hd_hi⟩ := desc_in_tabs P
  have hord : elemTabOffOf P ≤ descBaseOffOf P ∧
      descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ dfsTabOffOf P ∧
      dfsTabOffOf P + dfsTabBitsOf P = seedRegionOffOf P := by
    dsimp only [seedRegionOffOf, dfsTabOffOf, dfsScratchOffOf, descBaseOffOf, mmBufOffOf,
      mmActOffOf]
    omega
  obtain ⟨c4, c5, c6⟩ := hord
  have hfb_w : descFieldBits P ≤ w := Nat.clog_le_of_le_pow ((canonicalSchedule_univ h).symm ▸ hU)
  have hdsc (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) :
      readLevelDescPure ⟨0, descBaseOffOf P, descFieldBits P, w, ℓ⟩ tm =
        readLevelDescPure ⟨sb, descBaseOffOf P, descFieldBits P, w, ℓ⟩ mem :=
    readLevelDescPure_eq_of_enc fun k => by
      rw [encLevelDesc_readLevelDescPure]
      have hk := StrideOmega.mul_add_le_of_lt (s := descFieldBits P) k.isLt
      have hℓ' := StrideOmega.mul_add_le_of_lt (s := 24 * descFieldBits P)
        (by omega : ℓ < P.depth + 1)
      dsimp only
      exact hrd hfb_w (by omega) (by omega)
  have heb_w (h3 : 3 ≤ P.depth) : tl.dfs.dfsEntryBits ≤ w := by
    obtain ⟨-, heb, -⟩ := canonical_dfs_bit_bounds h hU (base := base) h3
    exact heb.le
  have hdfs (h3 : 3 ≤ P.depth) (M : ℕ)
      (hM : M < 2 ^ sub3TotalBits P (leafSubBitsOf P)) (id3 : Fin (2 ^ P.idBits 3)) :=
    hrd (off := dfsTabOffOf P + ((M <<< P.idBits 3) + id3.val) * tl.dfs.dfsEntryBits)
      (heb_w h3) (by omega) (by
      have hidx : (M <<< P.idBits 3) + id3.val <
          2 ^ (sub3TotalBits P (leafSubBitsOf P) + P.idBits 3) := by
        rw [Nat.shiftLeft_eq, Nat.pow_add]
        exact mul_add_lt_mul_bound hM id3.isLt
      have hs := StrideOmega.mul_add_le_of_lt (s := tl.dfs.dfsEntryBits) hidx
      dsimp only [P, dfsTabBitsOf, tl, canonicalTreeLayout, mkCanonicalDfsEnv] at c6 hs h3 ⊢
      rw [ite_eq_left h3] at c6
      omega)
  have he_s : elemTabOffOf P ≤ seedRegionOffOf P := by omega
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6⟩
    obtain ⟨b1, b2, b3, b4⟩ := tabs_prefix_congr_w h hU
      (fun _ _ hk ha hb => hrd hk ha (hb.trans he_s)) ⟨a1, a2, a3, a4⟩
    exact ⟨b1, b2, b3, b4, fun ℓ hℓ => (hdsc ℓ hℓ).trans (a5 ℓ hℓ),
      dfsTabRep_congr_base hdfs a6⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6⟩
    obtain ⟨b1, b2, b3, b4⟩ := tabs_prefix_congr_w h hU
      (fun _ _ hk ha hb => (hrd hk ha (hb.trans he_s)).symm) ⟨a1, a2, a3, a4⟩
    exact ⟨b1, b2, b3, b4, fun ℓ hℓ => (hdsc ℓ hℓ).symm.trans (a5 ℓ hℓ),
      dfsTabRep_congr_base (fun h3 M hM id3 => (hdfs h3 M hM id3).symm) a6⟩

private theorem sub3_node_core_eq {w fr base j : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hfr : base + totalSpaceWords h w ≤ fr)
    (hlen : sub3TotalBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h)) ≤ w)
    (h3j : 3 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes j)) (mem : ℕ → ℕ) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    let r := (coreLayout h w base).get (ofMemStore w fr mem)
    let cb := cumBranchFrom P 3 j
    let nOff := sub3NodeOff P (u.val / 2 ^ cb) j (u.val % 2 ^ cb)
    extractNodeSeed P j 0 0 P.cap w
        (((nodeSpanWith h .seeds j u.val .sub3Seed).get r).packWords w) =
      extractNodeSeed P j sb nOff P.cap w mem ∧
    (j < P.depth → ∀ tm : StorageTableMeta (P.idBits j) (P.tableCap j),
      InnerTableMetaRep ⟨w, 0, 0, 0, P.tableCap j, P.idBits j, 0, 0⟩ tm
          (((nodeSpanWith h .seeds j u.val .nodeMeta).get r).packWords w) ↔
        InnerTableMetaRep ⟨w, sb, nOff + P.nodeHashSeedBits j, 0, P.tableCap j, P.idBits j, 0, 0⟩
          tm mem) ∧
    (j = P.depth →
      ((nodeSpanWith h .seeds j u.val .nodeMeta).get r).readBits 0 (leafSubBitsOf P) =
        readBitsAt sb (nOff + P.nodeHashSeedBits j) (leafSubBitsOf P) w mem) := by
  intro P sb r cb nOff
  have hfit := nodeSpanWith_fit h (Or.inl rfl) (Nat.le_of_succ_le h3j) hjd u.isLt
  have hnb_w : sub3NodeBits P (leafSubBitsOf P) j ≤ w :=
    (sub3_node_bounds P h3j hjd u).1.trans hlen
  have hns_w : P.nodeHashSeedBits j ≤ w := (Nat.le_add_right _ _).trans hnb_w
  refine ⟨?_, fun hlt tm => ?_, fun hjeq => ?_⟩
  · refine extractNodeSeed_congr_of_slice (off₁ := 0) (off₂ := nOff) (relOff := 0)
      hns_w (Nat.zero_add _).le ?_
    dsimp only [r, sb, nOff, cb, P] at hns_w ⊢
    rw [readBitsAt_packWords _ hns_w, readBits_core_span h _ (hfit .sub3Seed) (off := 0)
      (by simp only [nodeSpanWith, ite_eq_left h3j, Nat.zero_add, le_refl]) hns_w hfr mem]
    simp only [nodeSpanWith, ite_eq_left h3j, sub3NodeOff, Nat.add_zero]
    rfl
  · have hnb : sub3NodeBits P (leafSubBitsOf P) j = P.nodeHashSeedBits j + nodeInnerMetaBits P j :=
      congrArg (P.nodeHashSeedBits j + ·) (ite_eq_left hlt)
    have hmw : nodeInnerMetaBits P j ≤ w := (Nat.le_add_left _ _).trans (hnb.symm.le.trans hnb_w)
    obtain ⟨hmoff, hmlen⟩ := nodeSpan_inner_nodeMeta_eq h .seeds w sb hlt u.val
    have hm_rd : readBitsAt 0 0 (nodeInnerMetaBits P j) w
          (((nodeSpanWith h .seeds j u.val .nodeMeta).get r).packWords w) =
        readBitsAt sb (nOff + P.nodeHashSeedBits j) (nodeInnerMetaBits P j) w mem := by
      dsimp only [r, sb, nOff, cb, P] at hmw hmoff ⊢
      rw [readBitsAt_packWords _ hmw, readBits_core_span h _ (hfit .nodeMeta)
        ((Nat.zero_add _).trans hmlen.symm).le hmw hfr mem, Nat.add_zero, hmoff]
      dsimp only [nodeInnerTableEnv]
      rw [ite_eq_right (Nat.not_lt.mpr h3j)]
    let e0 : InnerTableEnv := ⟨w, 0, 0, 0, P.tableCap j, P.idBits j, 0, 0⟩
    let e1 : InnerTableEnv :=
      ⟨w, sb, nOff + P.nodeHashSeedBits j, 0, P.tableCap j, P.idBits j, 0, 0⟩
    exact ⟨fun hm => @InnerTableMetaRep.congr e0 e1 tm _ _ le_rfl rfl rfl hm hm_rd.symm,
      fun hm => @InnerTableMetaRep.congr e1 e0 tm _ _ le_rfl rfl rfl hm hm_rd⟩
  · obtain rfl : j = (canonicalSchedule h).depth := hjeq
    obtain ⟨hmoff, hmlen⟩ := nodeSpan_leaf_nodeMeta_eq h .seeds w base u
    obtain ⟨hlsub, hnb, -⟩ := leafSub_eq_ge3 (w := w) (base := base) h h3j u
    have hsb_w : leafSubBitsOf (canonicalSchedule h) ≤ w :=
      (Nat.le_add_left _ _).trans (hnb.symm.le.trans hnb_w)
    dsimp only [r, sb, nOff, cb, P]
    rw [readBits_core_span (w := w) h _ (hfit .nodeMeta) ((Nat.zero_add _).trans hmlen.symm).le
      hsb_w hfr mem, Nat.add_zero, hmoff, hlsub]

private theorem sub3Matches_core_iff {w fr base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hfr : base + totalSpaceWords h w ≤ fr)
    (st : (canonicalSchedule h).TreeState) (mem : ℕ → ℕ)
    (h3 : 3 ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let r := (coreLayout h w base).get (ofMemStore w fr mem)
    (∀ u₃ : Fin (P.numNodes 3),
      Sub3SubtreeMatches P P.cap w tl.mm.streamBase (leafSubBitsOf P) st u₃
        (readBitsAt tl.mm.streamBase (tl.dfs.sub3BaseOff + u₃.val * tl.dfs.sub3TotalBits)
          (sub3TotalBits P (leafSubBitsOf P)) w mem)) ↔
    sub3TotalBits P (leafSubBitsOf P) ≤ w ∧
    (∀ (j : ℕ) (h3j : 3 ≤ j) (hlt : j < P.depth) (u : Fin (P.numNodes j)),
      (st.inner j (Nat.le_of_succ_le h3j) hlt u).seed = extractNodeSeed P j 0 0 P.cap w
          (((nodeSpanWith h .seeds j u.val .sub3Seed).get r).packWords w) ∧
        InnerTableMetaRep ⟨w, 0, 0, 0, P.tableCap j, P.idBits j, 0, 0⟩
          (st.inner j (Nat.le_of_succ_le h3j) hlt u).table.tableMeta
          (((nodeSpanWith h .seeds j u.val .nodeMeta).get r).packWords w)) ∧
    (∀ u : Fin (P.numNodes P.depth),
      (st.leaves u).leafMeta.seed = extractNodeSeed P P.depth 0 0 P.cap w
          (((nodeSpanWith h .seeds P.depth u.val .sub3Seed).get r).packWords w) ∧
        ((nodeSpanWith h .seeds P.depth u.val .nodeMeta).get r).readBits 0 (leafSubBitsOf P) =
          (st.leaves u).toFixedEncoded.header.val / leafSpillRadix P ^ leafN P) := by
  intro P tl r
  refine ⟨fun hsub => ?_, fun ⟨hlen, hin, hlf⟩ u₃ => ?_⟩
  · obtain ⟨hlen, -, -⟩ := hsub ⟨0, P.numNodes_pos 3⟩
    have hdiv {j : ℕ} (h3j : 3 ≤ j) (u : Fin (P.numNodes j)) :
        u.val / 2 ^ cumBranchFrom P 3 j < P.numNodes 3 := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq
      u.isLt ((numNodes_eq_mul_two_pow_cumBranchFrom P h3j).trans (Nat.mul_comm _ _)))
    have hueq {j : ℕ} (h3j : 3 ≤ j) (u : Fin (P.numNodes j)) :
        (⟨((u.val / 2 ^ cumBranchFrom P 3 j) <<< cumBranchFrom P 3 j) +
            u.val % 2 ^ cumBranchFrom P 3 j,
          sub3_u_val_lt P h3j ⟨_, hdiv h3j u⟩ (Nat.mod_lt u.val (Nat.two_pow_pos _))⟩ :
          Fin (P.numNodes j)) = u := Fin.ext (by
      dsimp only
      rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.div_add_mod])
    refine ⟨hlen, fun j h3j hlt u => ?_, fun u => ?_⟩
    · obtain ⟨-, -, hbody⟩ := hsub ⟨_, hdiv h3j u⟩
      obtain ⟨hs, hm⟩ := hbody _ mem rfl j h3j hlt.le _ (Nat.mod_lt u.val (Nat.two_pow_pos _))
      obtain ⟨hsd, hmt, -⟩ := sub3_node_core_eq h hfr hlen h3j hlt.le u mem
      rw [sub3NodeOff_eq] at hsd hmt
      rw [dite_eq_left hlt, hueq h3j u] at hm
      rw [hueq h3j u] at hs
      exact ⟨(st.seeds_inner (Nat.le_of_succ_le h3j) hlt hlt.le u).symm.trans (hs.trans hsd.symm),
        (hmt hlt _).mpr hm⟩
    · obtain ⟨-, -, hbody⟩ := hsub ⟨_, hdiv (j := P.depth) h3 u⟩
      obtain ⟨hs, hm⟩ := hbody _ mem rfl P.depth h3 le_rfl _ (Nat.mod_lt u.val (Nat.two_pow_pos _))
      obtain ⟨hsd, -, hlf⟩ := sub3_node_core_eq h hfr hlen h3 le_rfl u mem
      rw [sub3NodeOff_eq] at hsd hlf
      rw [dite_eq_right (Nat.lt_irrefl P.depth)] at hm
      rw [hueq (j := P.depth) h3 u] at hs
      have hse := congrArg (fun v : Fin (P.numNodes P.depth) => (Cslib.BitString.subsetEquiv
        (2 ^ P.idBits P.depth) (P.nLow P.depth) ⟨(st.leaves v).dom, (st.leaves v).card_dom⟩).val)
        (hueq (j := P.depth) h3 u)
      exact ⟨(st.seeds_depth le_rfl u).symm.trans (hs.trans hsd.symm),
        ((hlf rfl).trans (hm.trans hse)).trans (leaf_header_div_eq_subset P (st.leaves u)).symm⟩
  · refine sub3SubtreeMatches_of_slice hlen fun j h3j hjd v_rel hv_rel => ?_
    intro u_j nOff
    obtain ⟨hq, hrem⟩ := shiftLeft_add_div_mod (q := u₃.val) hv_rel
    obtain ⟨hsd, hmt, hls⟩ := sub3_node_core_eq h hfr hlen h3j hjd u_j mem
    dsimp only [u_j, P] at hsd hmt hls hq hrem
    rw [hq, hrem, sub3NodeOff_eq] at hsd hmt hls
    by_cases hlt : j < P.depth
    · obtain ⟨hsi, hmi⟩ := hin j h3j hlt u_j
      rw [dite_eq_left hlt]
      exact ⟨(st.seeds_inner (Nat.le_of_succ_le h3j) hlt hjd u_j).trans (hsi.trans hsd),
        (hmt hlt _).mp hmi⟩
    · obtain rfl : j = P.depth := Nat.le_antisymm hjd (Nat.le_of_not_lt hlt)
      obtain ⟨hsl, hsub_eq⟩ := hlf u_j
      rw [dite_eq_right hlt]
      exact ⟨(st.seeds_depth hjd u_j).trans (hsl.trans hsd),
        ((hls rfl).symm.trans hsub_eq).trans (leaf_header_div_eq_subset P (st.leaves u_j))⟩

private theorem hdr_top_core_eq {w fr base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ fr) (mem : ℕ → ℕ) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    let r := (coreLayout h w base).get (ofMemStore w fr mem)
    (r .hdr).readBits 0 (sentCountBitsOf P) = readBitsAt sb 0 (sentCountBitsOf P) w mem ∧
    (r .hdr).readBits (sentCountBitsOf P) 1 = readBitsAt sb (sentCountBitsOf P) 1 w mem ∧
    extractNodeSeed P 0 0 0 P.cap w (((topSeedSpan P).get r).packWords w) =
      extractNodeSeed P 0 sb (seedBaseOffOf P 0) P.cap w mem := by
  intro P sb r
  obtain ⟨hw, -, hpb⟩ := basic_widths_of_hU h hU
  have hsc_w : sentCountBitsOf P ≤ w :=
    (Nat.clog_mono_right 2 (Nat.add_le_add_left (by decide : 1 ≤ 2) _)).trans hpb
  have hpc := readBits_core_stream h (r := .hdr) (off := sentCountBitsOf P) (k := 1) hw (by
    change 0 + sentCountBitsOf P + 1 ≤ schemeBitOffOf P
    dsimp only [schemeBitOffOf]
    omega) hfr mem
  rw [show coreStreamCut h CoreRegion.hdr.toFin.val + sentCountBitsOf P =
    sentCountBitsOf P from Nat.zero_add _] at hpc
  refine ⟨readBits_core_stream h (r := .hdr) (off := 0) hsc_w (by
      change 0 + 0 + sentCountBitsOf P ≤ schemeBitOffOf P
      dsimp only [schemeBitOffOf]
      omega) hfr mem, hpc, ?_⟩
  have h0 := seed_span_core_eq h hU hfr (Nat.zero_le P.depth) (P.numNodes_pos 0) mem
  simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mul, Nat.add_zero] at h0
  exact h0

private theorem treeStoreRep_of_treeMemRep {w fr base padCard : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ fr)
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem : ℕ → ℕ}
    (hm : TreeMemRep h w base scheme st padCard mem) :
    TreeStoreRep h w scheme st padCard ((coreLayout h w base).get (ofMemStore w fr mem)) := by
  let P := canonicalSchedule h
  let r := (coreLayout h w base).get (ofMemStore w fr mem)
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨hsc_rd, hpc_rd, htop_rd⟩ := hdr_top_core_eq h hU hfr mem
  have hVw : V ≤ 2 ^ w := hm.val_le_two_pow
  obtain ⟨cnts, vals, hpool, hrn⟩ := (rootStorageRep_core_iff h hU hVw hfr st.roots mem fun u₁ =>
    (st.seeds_one h1d u₁).symm.trans ((hm.nodeSeedsRep 1 le_rfl h1d u₁).trans
      (seed_span_core_eq h hU hfr h1d u₁.isLt mem).symm)).mp hm.rootRep
  have hs3 (h3 : 3 ≤ P.depth) := ((sub3Matches_core_iff h hfr st mem h3).mp (hm.sub3Matches h3)).2
  refine ⟨hVw, (clmulRep_core_iff h hU hfr mem).mp hm.clmulRep,
    ⟨hsc_rd.trans hm.sentCount_eq, hm.padCard_eq.1, hpc_rd.trans hm.padCard_eq.2⟩,
    (staticTabsRep_core_iff h hU hfr scheme mem).mp
      ⟨hm.schemeExtracted, hm.mmTabRep, hm.mmTransRep, hm.chooseRep, hm.descRep, hm.dfsTabRep⟩,
    (st.seeds_zero (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩).symm.trans
      (hm.topSeedRep.trans htop_rd.symm),
    cnts, vals, hpool, fun u₁ => ⟨hrn u₁, fun _ =>
      (SubtreeRep.iff_forall_inSubtree h (Or.inl rfl) 2 le_rfl P.two_le_depth _ r).mpr
        ⟨fun j h2j hlt v _ => ?_, fun v _ => ?_⟩⟩⟩
  · obtain ⟨hmt, hqw, hvw, hq, hv⟩ :=
      (innerTableRep_core_iff h h2j hlt v hfr _ mem).mp (hm.innerRep j h2j hlt v)
    exact ⟨(st.seeds_inner h2j hlt hlt.le v).symm.trans
        ((hm.nodeSeedsRep j (Nat.one_le_of_lt h2j) hlt.le v).trans
          (seed_span_core_eq h hU hfr hlt.le v.isLt mem).symm),
      hmt, hqw, hvw, hq, hv,
      fun h3j => ((hs3 (h3j.trans hlt.le)).1 j h3j hlt v).1,
      (waitRep_core_iff h h2j hlt.le v hfr _ mem).mp
        (st.nodeWait_inner h2j hlt hlt.le v ▸ hm.waitRep j h2j hlt.le v)⟩
  · obtain ⟨hwf, hsb, hsp, hsl⟩ :=
      (splitLeafRep_core_iff h hU hVw hfr v scheme _ mem).mp (hm.leavesRep v)
    exact ⟨(st.seeds_depth le_rfl v).symm.trans ((hm.nodeSeedsRep P.depth h1d le_rfl v).trans
        (seed_span_core_eq h hU hfr le_rfl v.isLt mem).symm),
      hwf, hsb, hsp, hsl,
      fun h3 => ((hs3 h3).2 v).1,
      (waitRep_core_iff h P.two_le_depth le_rfl v hfr _ mem).mp
        (st.nodeWait_depth P.two_le_depth le_rfl v ▸ hm.waitRep P.depth P.two_le_depth le_rfl v)⟩

private theorem treeMemRep_of_treeStoreRep {w fr base padCard : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ fr)
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem : ℕ → ℕ}
    (hs : TreeStoreRep h w scheme st padCard ((coreLayout h w base).get (ofMemStore w fr mem))) :
    TreeMemRep h w base scheme st padCard mem := by
  let P := canonicalSchedule h
  let r := (coreLayout h w base).get (ofMemStore w fr mem)
  obtain ⟨hsc_rd, hpc_rd, htop_rd⟩ := hdr_top_core_eq h hU hfr mem
  obtain ⟨cnts, vals, hpool, hfor⟩ := hs.forest
  have hsub {j : ℕ} (h2j : 2 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)) :=
    ((RootSubtreeRep.focus h (Or.inl rfl) h2j hjd v _ r _).mp (hfor _)).1
  have hin (j : ℕ) (h2j : 2 ≤ j) (hlt : j < P.depth) (v : Fin (P.numNodes j)) :=
    ((SubtreeRep.iff_forall_inSubtree h (Or.inl rfl) j h2j hlt.le v r).mp
      (hsub h2j hlt.le v)).1 j h2j hlt v (P.inSubtree_refl v)
  have hlf (v : Fin (P.numNodes P.depth)) :=
    ((SubtreeRep.iff_forall_inSubtree h (Or.inl rfl) P.depth P.two_le_depth le_rfl v r).mp
      (hsub P.two_le_depth le_rfl v)).2 v (P.inSubtree_refl v)
  have hVw : V ≤ 2 ^ w := hs.val_le_two_pow
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := (staticTabsRep_core_iff h hU hfr scheme mem).mpr hs.tabsRep
  obtain ⟨hsc, hpc1, hpc⟩ := hs.hdrRep
  refine ⟨hVw, (clmulRep_core_iff h hU hfr mem).mpr hs.clmulRep, t1, t2, t3, t4, t5, t6,
    (st.seeds_zero _ _).trans (hs.topSeedRep.trans htop_rd),
    fun ℓ h1 hℓ u => ?_, fun h3 => ?_,
    (rootStorageRep_core_iff h hU hVw hfr st.roots mem
      fun u₁ => (hfor u₁).rootNode.seed_eq).mpr ⟨cnts, vals, hpool, fun u₁ => (hfor u₁).rootNode⟩,
    fun ℓ h2 hlt u => (innerTableRep_core_iff h h2 hlt u hfr _ mem).mpr
      ⟨(hin ℓ h2 hlt u).metaRep, (hin ℓ h2 hlt u).quotBits_le_w, (hin ℓ h2 hlt u).valBits_le_w,
       (hin ℓ h2 hlt u).quot_eq, (hin ℓ h2 hlt u).val_eq⟩,
    fun ℓ h2 hℓ u => ?_,
    fun u => (splitLeafRep_core_iff h hU hVw hfr u scheme _ mem).mpr
      ⟨(hlf u).wf, (hlf u).sub_eq, (hlf u).spill_eq, (hlf u).slots_eq⟩,
    hsc_rd.symm.trans hsc, ⟨hpc1, hpc_rd.symm.trans hpc⟩⟩
  · rcases eq_or_lt_of_le h1 with rfl | h2
    · exact (st.seeds_one hℓ u).trans
        ((hfor u).rootNode.seed_eq.trans (seed_span_core_eq h hU hfr hℓ u.isLt mem))
    · rcases lt_or_eq_of_le hℓ with hlt | rfl
      · exact (st.seeds_inner h2 hlt hℓ u).trans
          ((hin ℓ h2 hlt u).seed_eq.trans (seed_span_core_eq h hU hfr hℓ u.isLt mem))
      · exact (st.seeds_depth hℓ u).trans
          ((hlf u).seed_eq.trans (seed_span_core_eq h hU hfr hℓ u.isLt mem))
  · obtain ⟨-, hlen, -⟩ := t6 h3
    exact (sub3Matches_core_iff h hfr st mem h3).mpr ⟨hlen,
      fun j h3j hlt u => ⟨(hin j (Nat.le_of_succ_le h3j) hlt u).sub3Seed_eq h3j,
        (hin j (Nat.le_of_succ_le h3j) hlt u).metaRep⟩,
      fun u => ⟨(hlf u).sub3Seed_eq h3, (hlf u).sub_eq⟩⟩
  · rcases lt_or_eq_of_le hℓ with hlt | rfl
    · rw [st.nodeWait_inner h2 hlt hℓ u]
      exact (waitRep_core_iff h h2 hℓ u hfr _ mem).mpr (hin ℓ h2 hlt u).waitRep
    · rw [st.nodeWait_depth h2 hℓ u]
      exact (waitRep_core_iff h h2 hℓ u hfr _ mem).mpr (hlf u).waitRep

/-- Full equivalence between flat `Layout.TreeMemRep` and the recursive `TreeStoreRep` on
`(coreLayout h w base).get (ofMemStore w fr mem)` whenever `U ≤ 2 ^ w` and
`base + totalSpaceWords h w ≤ fr` (both invariants carry `V ≤ 2 ^ w`). -/
theorem treeMemRep_iff_treeStoreRep {w fr base padCard : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ fr)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (mem : ℕ → ℕ) :
    TreeMemRep h w base scheme st padCard mem ↔
    TreeStoreRep h w scheme st padCard
      ((coreLayout h w base).get (ofMemStore w fr mem)) :=
  ⟨treeStoreRep_of_treeMemRep h hU hfr, treeMemRep_of_treeStoreRep h hU hfr⟩

/-! ## Section 5: Flat `TreeMemRep` Framing via `TreeStoreRep` -/

/-- Projected `CoreRegion` address-space store of flat memory `mem` at `base` with frontier
`base + totalSpaceWords h w`. -/
abbrev coreView (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) (mem : ℕ → ℕ) :
    AddressSpaceStore CoreRegion :=
  (coreLayout h w base).get (ofMemStore w (base + totalSpaceWords h w) mem)

private abbrev nodeWriteFp (h : ValidRegime U V n R p_min q_min p_max q_max)
    (ℓ u : ℕ) (S : Set NodeSlot) : StoreFootprint CoreRegion :=
  ⟨fun rg => Set.ofPred fun i => rg ∈ nonRepStreamRegions ∨
    ∃ f ∈ S, (nodeSpanWith h .seeds ℓ u f).port = rg ∧
      i ∈ (nodeSpanWith h .seeds ℓ u f).bits, ∅⟩

/-- Preserve `TreeMemRep` and `rootForestPot` across a memory mutation when `ClmulTabRep` holds on
`mem'`, every single bit in `[0, workTmpHdrOffOf P)` or `[forestBitOffOf P, layoutTotalBits h - 1)`
outside the `S`-selected `NodeSlot`s of `(ℓ, u)` (`2 ≤ ℓ ≤ depth`) agrees with `mem₀`, all other
state components match `st`, and the local `InnerNodeRep` or `LeafNodeRep` at `(ℓ, u)` is
re-established from the preserved non-`S` slot views. -/
theorem treeMemRep_of_node_slots {w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w) (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) (S : NodeSlot → Prop)
    (hbit : ∀ o, (o + 1 ≤ workTmpHdrOffOf (canonicalSchedule h) ∨
        (forestBitOffOf (canonicalSchedule h) ≤ o ∧ o + 1 ≤ layoutTotalBits h - 1)) →
      (∀ f, S f → let p := nodeSpanWith h .seeds ℓ u.val f
        o + 1 ≤ coreStreamCut h p.port.toFin.val + p.off ∨
          coreStreamCut h p.port.toFin.val + p.off + p.len ≤ o) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o 1 w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o 1 w mem₀)
    (htop : st'.topSeed = st.topSeed) (hsc : st'.sentCount = st.sentCount)
    (hroots : st'.roots = st.roots)
    (hinner_ne : ∀ (j : ℕ) (h2j : 2 ≤ j) (hltj : j < (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (∀ he : j = ℓ, he ▸ v ≠ u) → st'.inner j h2j hltj v = st.inner j h2j hltj v)
    (hleaves_ne : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      (∀ he : (canonicalSchedule h).depth = ℓ, he ▸ v ≠ u) → st'.leaves v = st.leaves v)
    (hself_in : ∀ hlt : ℓ < (canonicalSchedule h).depth,
      InnerNodeRep (canonicalSchedule h) w ℓ (st.inner ℓ h2 hlt u)
        (fun f => (nodeSpanWith h .seeds ℓ u.val f).get (coreView h w base mem₀)) →
      (∀ f, ¬ S f → (nodeSpanWith h .seeds ℓ u.val f).get (coreView h w base mem') =
        (nodeSpanWith h .seeds ℓ u.val f).get (coreView h w base mem₀)) →
      InnerNodeRep (canonicalSchedule h) w ℓ (st'.inner ℓ h2 hlt u)
        (fun f => (nodeSpanWith h .seeds ℓ u.val f).get (coreView h w base mem')))
    (hself_lf : ∀ heq : ℓ = (canonicalSchedule h).depth,
      LeafNodeRep (canonicalSchedule h) w scheme (st.leaves (heq ▸ u))
        (fun f => (nodeSpanWith h .seeds ℓ u.val f).get (coreView h w base mem₀)) →
      (∀ f, ¬ S f → (nodeSpanWith h .seeds ℓ u.val f).get (coreView h w base mem') =
        (nodeSpanWith h .seeds ℓ u.val f).get (coreView h w base mem₀)) →
      LeafNodeRep (canonicalSchedule h) w scheme (st'.leaves (heq ▸ u))
        (fun f => (nodeSpanWith h .seeds ℓ u.val f).get (coreView h w base mem'))) :
    TreeMemRep h w base scheme st' padCard mem' ∧
    rootForestPot (canonicalTreeLayout h w base).fe mem' =
      rootForestPot (canonicalTreeLayout h w base).fe mem₀ := by
  let F := nodeWriteFp h ℓ u.val (Set.ofPred S)
  have hmod : ModifiesStore F (coreView h w base mem₀) (coreView h w base mem') :=
    coreModifies_of_readBitsAt h F
      (fun _ _ hn => Set.mem_ofPred_eq.mpr (Or.inl (Set.mem_ofPred_eq.mpr
        (hn.elim Or.inl fun he => Or.inr (Or.inr (Or.inr he))))))
      fun rg j _ h26 hj hout => by
        have hnr : ¬ (11 ≤ rg.toFin.val ∧ rg.toFin.val < 23) := fun hw =>
          hout (Set.mem_ofPred_eq.mpr (Or.inl (Set.mem_ofPred_eq.mpr
            (Or.inr (Or.inr (Or.inl hw))))))
        refine hbit _ ?_ fun f hf => ?_
        · rcases Nat.lt_or_ge rg.toFin.val 11 with h11 | h11
          · exact Or.inl (hj.trans_le (coreStreamCut_mono h h11))
          · exact Or.inr ⟨(coreStreamCut_mono h (by omega : 23 ≤ rg.toFin.val)).trans
              (Nat.le_add_right _ _), hj.trans_le (coreStreamCut_mono h h26)⟩
        · have hpfit := nodeSpanWith_fit h (Or.inl rfl) h2 hℓ u.isLt f
          dsimp only at hpfit ⊢
          rcases Nat.lt_trichotomy rg.toFin.val (nodeSpanWith h .seeds ℓ u.val f).port.toFin.val
            with hlt | heq | hgt
          · exact Or.inl (hj.trans_le ((coreStreamCut_mono h hlt).trans (Nat.le_add_right _ _)))
          · have hpe : (nodeSpanWith h .seeds ℓ u.val f).port = rg :=
              CoreRegion.toFin_injective (Fin.ext heq.symm)
            have hnj : j ∉ (nodeSpanWith h .seeds ℓ u.val f).bits := fun hjb =>
              hout (Set.mem_ofPred_eq.mpr (Or.inr ⟨f, Set.mem_ofPred_eq.mpr hf, hpe, hjb⟩))
            rw [hpe]
            simp only [BitSpan.bits, Set.mem_Ico] at hnj
            omega
          · exact Or.inr ((hpfit.trans (coreStreamCut_mono h hgt)).trans (Nat.le_add_right _ _))
  have hpeq (rg : CoreRegion) (hrg : rg = .rootMeta ∨ rg = .rootPoolDir) :=
    hmod.toBits_eq (Set.notMem_empty rg) fun _ hi => (Set.mem_ofPred_eq.mp hi).elim
      (by
        rcases hrg with rfl | rfl <;>
          simp only [nonRepStreamRegions, Set.mem_ofPred_eq] <;> decide)
      (fun ⟨f, _, hp, _⟩ => by
        rcases hrg with rfl | rfl <;> cases f <;>
          dsimp only [nodeSpanWith] at hp <;> (try split_ifs at hp) <;> cases hp)
  refine ⟨?_, rootForestPot_congr h hU le_rfl (hpeq .rootMeta (Or.inl rfl))
    (hpeq .rootPoolDir (Or.inr rfl))⟩
  exact (treeMemRep_iff_treeStoreRep h hU le_rfl scheme st' mem').mpr <|
    ((treeMemRep_iff_treeStoreRep h hU le_rfl scheme st mem₀).mp hrep0).of_node_write
      h2 hℓ u hmod (fun _ => Set.notMem_empty _)
      (fun _ _ hi => Set.mem_ofPred_eq.mp hi) ((clmulRep_core_iff h hU le_rfl mem').mp hclmul)
      htop hsc hroots hinner_ne hleaves_ne
      (fun hlt h0 hk => hself_in hlt h0 fun f hf => hk f fun hc => hf (Set.mem_ofPred_eq.mp hc))
      (fun heq h0 hk => hself_lf heq h0 fun f hf => hk f fun hc => hf (Set.mem_ofPred_eq.mp hc))

/-- Non-workspace frame congruence for `TreeMemRep` and `rootForestPot`: any memory mutation
preserving the `clmul` table and every single bit in the pre-workspace prefix
`[0, workTmpHdrOffOf P)` and the post-workspace payload
`[forestBitOffOf P, layoutTotalBits h - 1)` preserves both
`TreeMemRep h w base scheme st padCard` and `rootForestPot tl.fe`. -/
theorem congrTreeMemRep_nonwork {w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hrep : TreeMemRep h w base scheme st padCard mem)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (hrba_pre : ∀ off, off + 1 ≤ workTmpHdrOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off 1 w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off 1 w mem)
    (hrba_pay : ∀ off,
      forestBitOffOf (canonicalSchedule h) ≤ off → off + 1 ≤ layoutTotalBits h - 1 →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off 1 w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off 1 w mem) :
    TreeMemRep h w base scheme st padCard mem' ∧
    rootForestPot (canonicalTreeLayout h w base).fe mem' =
      rootForestPot (canonicalTreeLayout h w base).fe mem :=
  treeMemRep_of_node_slots hU hrep hclmul le_rfl (canonicalSchedule h).two_le_depth
    ⟨0, (canonicalSchedule h).numNodes_pos 2⟩ (fun _ => False)
    (fun o hwf _ => hwf.elim (hrba_pre o) fun ⟨hlo, hhi⟩ => hrba_pay o hlo hhi)
    rfl rfl rfl (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ h0 hk => Eq.mpr (congrArg (InnerNodeRep _ _ _ _) (funext fun f => hk f id)) h0)
    (fun _ h0 hk => Eq.mpr (congrArg (LeafNodeRep _ _ _ _) (funext fun f => hk f id)) h0)

/-- Whole-bitstream frame congruence for `TreeMemRep` and `rootForestPot`: any memory mutation
preserving the `clmul` table and every bitstream word in
`[streamBase, streamBase + packedWords (layoutTotalBits h) 1 w)` preserves both
`TreeMemRep h w base scheme st padCard` and `rootForestPot tl.fe`. -/
theorem congrTreeMemRep_stream {w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hrep : TreeMemRep h w base scheme st padCard mem)
    (hcl : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (hst : ∀ a, (canonicalTreeLayout h w base).mm.streamBase ≤ a →
      a < (canonicalTreeLayout h w base).mm.streamBase +
        packedWords (layoutTotalBits h) 1 w →
      mem' a = mem a) :
    let tl := canonicalTreeLayout h w base
    TreeMemRep h w base scheme st padCard mem' ∧
    rootForestPot tl.fe mem' = rootForestPot tl.fe mem := by
  have hw_pos : 0 < w := (basic_widths_of_hU h hU).1
  have r := canonical_region_order h
  have hwth_le : workTmpHdrOffOf (canonicalSchedule h) ≤ layoutTotalBits h :=
    (Nat.le_add_right _ _).trans
      (r.wth_fbo.le.trans (r.fbo_pay.trans (r.pay_sl.trans r.sl_lt_tb.le)))
  exact congrTreeMemRep_nonwork hU hrep hcl
    (fun _ hhi => readBitsAt_congr_of_add_le hw_pos (hhi.trans hwth_le) hst)
    (fun _ _ hhi =>
      readBitsAt_congr_of_add_le hw_pos (hhi.trans (Nat.sub_le (layoutTotalBits h) 1)) hst)

/-! ## Section 6: Non-Vacuity Witness -/

/-- Closed `ValidRegime` witness with `4 ≤ depth` (from `Ops.exists_validRegime_four_le_depth`)
instantiating `offSpine_disj_subtree` with `BitLayout.get_eq_of_disjoint` for a level-3 `.wait`
write (on both `.seeds` and `.altSeeds`), `RootSubtreeRep.focus`, `treeMemRep_iff_treeStoreRep`,
workspace non-emptiness with `congrTreeMemRep_nonwork` on a single-bit workspace write, and
`congrTreeMemRep_stream` on a word update immediately past the bitstream (quantified over
`scheme`, `st`, `padCard`, and `mem`; `TreeMemRep` initialization is deferred under `#5349`). -/
private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1)
        (h4 : 4 ≤ (canonicalSchedule h).depth),
      let P := canonicalSchedule h
      let u₃ : Fin (P.numNodes 3) := ⟨0, P.numNodes_pos 3⟩
      let h3 : 3 ≤ P.depth := Nat.le_of_succ_le h4
      (∀ (sp : CoreRegion) (hsp : sp = .seeds ∨ sp = .altSeeds)
          (r r' : AddressSpaceStore CoreRegion),
        ModifiesStore ((subtreeLayoutWith h sp hsp 3 (by decide) h3 u₃).lift
          (StoreFootprint.only {.here .wait})) r r' →
        (offSpineLayoutWith h sp hsp 3 h3 u₃).get r' =
          (offSpineLayoutWith h sp hsp 3 h3 u₃).get r) ∧
      (∀ scheme st tc (r : AddressSpaceStore CoreRegion) row,
        let u₁ := P.ancestorAt (Nat.one_le_of_lt (by decide : 2 ≤ 3)) u₃
        RootSubtreeRep P w scheme st u₁ tc
          ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get r) row ↔
        SubtreeRep P w scheme st 3 (by decide) h3 u₃
          ((subtreeLayoutWith h .seeds (Or.inl rfl) 3 (by decide) h3 u₃).get r) ∧
        AncSpineRep P w st 3 (by decide) h3 u₃ tc
          ((ancSpineLayoutWith h .seeds (Or.inl rfl) 3 (by decide) h3 u₃).get r) row ∧
        OffSpineRep P w scheme st 3 h3 u₃
          ((offSpineLayoutWith h .seeds (Or.inl rfl) 3 h3 u₃).get r)) ∧
      workTmpHdrOffOf P < forestBitOffOf P ∧
      (∀ scheme st padCard mem,
        (TreeMemRep h w 0 scheme st padCard mem ↔
          TreeStoreRep h w scheme st padCard
            ((coreLayout h w 0).get (ofMemStore w (totalSpaceWords h w) mem))) ∧
        (TreeMemRep h w 0 scheme st padCard mem →
          let tl := canonicalTreeLayout h w 0
          let mem' := writeBitsAt tl.mm.streamBase (workTmpHdrOffOf P) 1 w mem 1
          let endW := tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w
          let mem'' := Function.update mem endW (mem endW + 1)
          (TreeMemRep h w 0 scheme st padCard mem' ∧
            rootForestPot tl.fe mem' = rootForestPot tl.fe mem) ∧
          (TreeMemRep h w 0 scheme st padCard mem'' ∧
            rootForestPot tl.fe mem'' = rootForestPot tl.fe mem))) := by
  obtain ⟨L, hreg, hL1, h4⟩ := exists_validRegime_four_le_depth
  let P := canonicalSchedule hreg
  let tl := canonicalTreeLayout hreg (2 * L) 0
  have hw_pos : 0 < 2 * L := by omega
  have hws_lt : workTmpHdrOffOf P < forestBitOffOf P :=
    (Nat.le_add_right _ _).trans_lt (canonical_region_order hreg).wth_fbo
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L, hreg, h4,
    fun sp hsp _ _ hmod => BitLayout.get_eq_of_disjoint _ hmod (fun _ => Set.notMem_empty _)
      (offSpine_disj_subtree hreg hsp (by decide) (Nat.le_of_succ_le h4) _ _),
    fun _ _ tc r row =>
      RootSubtreeRep.focus hreg (Or.inl rfl) (by decide) (Nat.le_of_succ_le h4) _ tc r row,
    hws_lt, fun scheme st _ mem =>
      ⟨treeMemRep_iff_treeStoreRep hreg le_rfl (Nat.zero_add _).le scheme st mem,
        fun hrep => ?_⟩⟩
  let mem' := writeBitsAt tl.mm.streamBase (workTmpHdrOffOf P) 1 (2 * L) mem 1
  have hcl := hrep.clmulRep.congr (mem' := mem') hw_pos fun _ _ ha2 =>
    writeBitsAt_outside (base := tl.mm.streamBase) (k := 1) hw_pos
      (Nat.lt_succ_self (workTmpHdrOffOf P)) mem 1 fun hs => Nat.not_le.mpr ha2 hs.1
  let endW := tl.mm.streamBase + packedWords (layoutTotalBits hreg) 1 (2 * L)
  let mem'' := Function.update mem endW (mem endW + 1)
  have hcl'' := hrep.clmulRep.congr (mem' := mem'') hw_pos fun _ _ ha2 =>
    Function.update_of_ne
      (Nat.ne_of_lt (ha2.trans_le (Nat.le_add_right tl.mm.streamBase _))) _ _
  exact ⟨congrTreeMemRep_nonwork le_rfl hrep hcl
      (fun _ hhi => readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr hhi) mem 1)
      (fun _ hlo _ =>
        readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inl (hws_lt.trans_le hlo)) mem 1),
    congrTreeMemRep_stream le_rfl hrep hcl'' fun _ _ ha2 =>
      Function.update_of_ne (Nat.ne_of_lt ha2) _ _⟩

end Equiv

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace

end
