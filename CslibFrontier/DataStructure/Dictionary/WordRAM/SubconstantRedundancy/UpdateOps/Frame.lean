/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.NodeEnv
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Single-Region Write Framing and Canonical Leaf-Header Commit for `TreeMemRep`

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.3, 5.4, and 5.6). Routes single-region `TreeMemRep` and `rootForestPot` framing through
the recursive `SubtreeSpace.TreeStoreRep` view (via `treeMemRep_iff_treeStoreRep`,
`TreeStoreRep.of_node_write`, `TreeStoreRep.of_rootForest_write`, and `rootForestPot_congr`) and
provides the canonical `Memory.FramedTriple` specification for committing a staged leaf header back
through `Layout.commitLeafHdrGenProg`. Every theorem requires at most `U ≤ 2 ^ w` (no `V ≤ 2 ^ w`
bound); the three theorems that allow `P.depth = 2` retain a direct `Ops.Frame` branch for
`P.depth = 2 ∧ ¬ V ≤ 2 ^ w`, where `sub3Matches` and `innerRep` are vacuous.

## Main definitions

* `UpdateOps.PreWorkUpdatePost`: shared postcondition for pre-workspace canonical updates bundling
  frontier equality, word well-formedness, the updated `TreeMemRep`, `rootForestPot` preservation,
  and bitstream preservation at and above `workTmpHdrOffOf`.

## Main results

* `UpdateOps.commitLeaf_canonical_spec`: `CommitLeafHdrPre` and cost-`12` `Memory.FramedTriple`
  specification committing a staged `LeafMinimapRep` at `workTmpHdrOff` into `TreeMemRep` for
  `st.updateLeaf u ln'`.
* `UpdateOps.treeMemRep_of_root_write`, `UpdateOps.treeMemRep_of_inner_write`,
  `UpdateOps.treeMemRep_of_wait_write`: `TreeMemRep` (and, for inner-node and waiting-list
  writes, `rootForestPot`) preservation across single-node writes confined to the root forest, one
  inner node's metadata and payload slices, or one waiting-list slice.
* `UpdateOps.level_slot_disj`: ordered disjointness of a sub-interval inside slot `(j, v)` from
  slot `(ℓ, u)` across separated levels or distinct indices within a level.
* `UpdateOps.forest_ico_subset_stream`, `UpdateOps.clmul_of_stream_modifies`: inclusion of the
  canonical pre-forest bitstream word slice in the full canonical bitstream word slice, and
  preservation of the shared `ClmulTabRep` across any `Memory.Modifies` transition confined to
  `[tl.mm.streamBase, hi)`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

open Cslib.WordRAM
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
open Cslib.Tactic

/-! ## Section 1: Canonical Split-Leaf Header Commit -/

/-- Any sub-interval `[o, o + wd)` inside slot `(j, v)` is ordered-disjoint from slot `(ℓ, u)`
whenever earlier levels end at or before later level bases and `j = ℓ → v ≠ u`. -/
theorem level_slot_disj {baseOf strideOf : ℕ → ℕ} {j ℓ v u o wd : ℕ}
    (hlt : j < ℓ → baseOf j + v * strideOf j + strideOf j ≤ baseOf ℓ)
    (hgt : ℓ < j → baseOf ℓ + u * strideOf ℓ + strideOf ℓ ≤ baseOf j)
    (heq : j = ℓ → v ≠ u)
    (ha : baseOf j + v * strideOf j ≤ o)
    (hb : o + wd ≤ baseOf j + v * strideOf j + strideOf j) :
    o + wd ≤ baseOf ℓ + u * strideOf ℓ ∨ baseOf ℓ + u * strideOf ℓ + strideOf ℓ ≤ o := by
  rcases Nat.lt_trichotomy j ℓ with hjl | rfl | hℓj
  · exact Or.inl (hb.trans ((hlt hjl).trans (Nat.le_add_right _ _)))
  · have hne := heq rfl
    have ht := StrideOmega.mul_trichotomy v u (strideOf j)
    omega
  · exact Or.inr ((hgt hℓj).trans ((Nat.le_add_right _ _).trans ha))

/-- The canonical pre-forest bitstream word slice is contained in the full canonical bitstream
word slice. -/
theorem forest_ico_subset_stream {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    Set.Ico sb (sb + packedWords (forestBitOffOf (canonicalSchedule h)) 1 w) ⊆
      Set.Ico sb (sb + packedWords (layoutTotalBits h) 1 w) :=
  Set.Ico_subset_Ico_right (Nat.add_le_add_left
    (packedWords_mono (forestBitOff_lt_layoutTotalBits h).le le_rfl) _)

/-- Any memory transition modifying only words in `[tl.mm.streamBase, hi)` preserves the shared
Four-Russians `ClmulTabRep` stored strictly below `tl.mm.streamBase` (no `V` bound required). -/
theorem clmul_of_stream_modifies {U V n R p_min q_min p_max q_max w base hi : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s t : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hcl : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (hmod : Memory.Modifies (Set.Ico (canonicalTreeLayout h w base).mm.streamBase hi) s t) :
    ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w t.mem :=
  let hrdy := canonical_seedEvalReady_forest h hU hfr hcl
  hcl.congr (Nat.zero_lt_of_lt hrdy.h2bTri_lt) fun a _ ha2 =>
    hmod.2 a (ha2.trans_le hrdy.hfr_cl) fun hs => Nat.not_le.mpr ha2 hs.1

private theorem same_level_slot_disj (b s : ℕ) {v u o wd : ℕ} (hne : v ≠ u)
    (ha : b + v * s ≤ o) (hb : o + wd ≤ b + v * s + s) :
    o + wd ≤ b + u * s ∨ b + u * s + s ≤ o :=
  level_slot_disj (baseOf := fun _ => b) (strideOf := fun _ => s) (j := 0) (ℓ := 0)
    (fun h => (Nat.not_lt_zero 0 h).elim) (fun h => (Nat.not_lt_zero 0 h).elim)
    (fun _ => hne) ha hb

private abbrev nodeWriteFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (ℓ u : ℕ) (S : Set NodeSlot) : StoreFootprint CoreRegion :=
  ⟨fun rg => Set.ofPred fun i => rg ∈ nonRepStreamRegions ∨
    ∃ f ∈ S, (nodeSpanWith h .seeds ℓ u f).port = rg ∧
      i ∈ (nodeSpanWith h .seeds ℓ u f).bits, ∅⟩

private theorem val_le_of_rep {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem : ℕ → ℕ}
    (hrep : TreeMemRep h w base scheme st padCard mem)
    (hV : (canonicalSchedule h).depth = 2 → V ≤ 2 ^ w) : V ≤ 2 ^ w :=
  (eq_or_lt_of_le (canonicalSchedule h).two_le_depth).elim (fun hd => hV hd.symm) fun hlt =>
    (canonicalSchedule_valBound h).symm.le.trans ((Nat.le_pow_clog Nat.one_lt_two _).trans
      (Nat.pow_le_pow_right Nat.two_pos
        (hrep.innerRep 2 le_rfl hlt ⟨0, (canonicalSchedule h).numNodes_pos 2⟩).valBits_le_w))

private abbrev coreView {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) (mem : ℕ → ℕ) :
    AddressSpaceStore CoreRegion :=
  (coreLayout h w base).get (ofMemStore w (base + totalSpaceWords h w) mem)

private theorem treeMemRep_of_node_slots {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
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
        forestBitOffOf (canonicalSchedule h) ≤ o) →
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
    (hself_lf : ∀ (heq : ℓ = (canonicalSchedule h).depth), V ≤ 2 ^ w →
      LeafNodeRep (canonicalSchedule h) w scheme (st.leaves (heq ▸ u))
        (fun f => (nodeSpanWith h .seeds ℓ u.val f).get (coreView h w base mem₀)) →
      (∀ f, ¬ S f → (nodeSpanWith h .seeds ℓ u.val f).get (coreView h w base mem') =
        (nodeSpanWith h .seeds ℓ u.val f).get (coreView h w base mem₀)) →
      LeafNodeRep (canonicalSchedule h) w scheme (st'.leaves (heq ▸ u))
        (fun f => (nodeSpanWith h .seeds ℓ u.val f).get (coreView h w base mem')))
    (hd2 : (canonicalSchedule h).depth = 2 → TreeMemRep h w base scheme st' padCard mem') :
    TreeMemRep h w base scheme st' padCard mem' ∧
    rootForestPot (canonicalTreeLayout h w base).fe mem' =
      rootForestPot (canonicalTreeLayout h w base).fe mem₀ := by
  let fr := base + totalSpaceWords h w
  let F := nodeWriteFp h ℓ u.val (Set.ofPred S)
  have hmod : ModifiesStore F
      ((coreLayout h w base).get (ofMemStore w fr mem₀))
      ((coreLayout h w base).get (ofMemStore w fr mem')) :=
    coreModifies_of_readBitsAt h F
      (fun _ _ hn => Set.mem_ofPred_eq.mpr (Or.inl (Set.mem_ofPred_eq.mpr
        (hn.elim Or.inl fun he => Or.inr (Or.inr (Or.inr he))))))
      fun rg j _ _ hj hout => by
        have hnr : ¬ (11 ≤ rg.toFin.val ∧ rg.toFin.val < 23) := fun hw =>
          hout (Set.mem_ofPred_eq.mpr (Or.inl (Set.mem_ofPred_eq.mpr
            (Or.inr (Or.inr (Or.inl hw))))))
        refine hbit _ ?_ fun f hf => ?_
        · rcases Nat.lt_or_ge rg.toFin.val 11 with h11 | h11
          · exact Or.inl (hj.trans_le (coreStreamCut_mono h h11))
          · exact Or.inr ((coreStreamCut_mono h (by omega : 23 ≤ rg.toFin.val)).trans
              (Nat.le_add_right _ _))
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
  by_cases hV : (canonicalSchedule h).depth = 2 → V ≤ 2 ^ w
  · exact (treeMemRep_iff_treeStoreRep h hU hV le_rfl scheme st' mem').mpr <|
      ((treeMemRep_iff_treeStoreRep h hU hV le_rfl scheme st mem₀).mp hrep0).of_node_write
        h2 hℓ u hmod (fun _ => Set.notMem_empty _)
        (fun _ _ hi => Set.mem_ofPred_eq.mp hi) ((clmulRep_core_iff h hU le_rfl mem').mp hclmul)
        htop hsc hroots hinner_ne hleaves_ne
        (fun hlt h0 hk => hself_in hlt h0 fun f hf => hk f fun hc => hf (Set.mem_ofPred_eq.mp hc))
        (fun heq h0 hk => hself_lf heq (val_le_of_rep hrep0 hV) h0
          fun f hf => hk f fun hc => hf (Set.mem_ofPred_eq.mp hc))
  · exact hd2 (by_contra fun hn => hV fun he => (hn he).elim)

private theorem treeMemRep_of_leaf_write {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem₀ mem₂ : ℕ → ℕ}
    (hU : U ≤ 2 ^ w) (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem₂)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (ln' : (canonicalSchedule h).LeafNode)
    (hseed_ln : ln'.leafMeta.seed = (st.leaves u).leafMeta.seed)
    (hwait_ln : ln'.leafMeta.wait = (st.leaves u).leafMeta.wait)
    (hsplit : SplitLeafRep (canonicalTreeLayout h w base).leafStageEnv
      (canonicalTreeLayout h w base).sp.memBits
      ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth)
      (canonicalSchedule h).valBound scheme u.val ln'.toFixedEncoded mem₂)
    (hpre_r : ∀ off width, off + width ≤ workTmpHdrOffOf (canonicalSchedule h) →
      (off + width ≤ leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val ∨
        leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val +
          leafSubBitsOf (canonicalSchedule h) ≤ off) →
      (off + width ≤ leafSpillHdrBitOff (canonicalTreeLayout h w base).leafStageEnv u.val ∨
        leafSpillHdrBitOff (canonicalTreeLayout h w base).leafStageEnv u.val +
          leafSpillHdrBitsOf (canonicalSchedule h) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₂ =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (hpost_r : ∀ off width, forestBitOffOf (canonicalSchedule h) ≤ off →
      (off + width ≤ leafSlotsBitOff (canonicalTreeLayout h w base).leafStageEnv
          (canonicalTreeLayout h w base).sp.memBits u.val ∨
        leafSlotsBitOff (canonicalTreeLayout h w base).leafStageEnv
          (canonicalTreeLayout h w base).sp.memBits u.val +
          (canonicalTreeLayout h w base).mm.nLeaf *
            (canonicalTreeLayout h w base).sp.memBits ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₂ =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    TreeMemRep h w base scheme (st.updateLeaf u ln') padCard mem₂ ∧
    rootForestPot (canonicalTreeLayout h w base).fe mem₂ =
      rootForestPot (canonicalTreeLayout h w base).fe mem₀ := by
  let P := canonicalSchedule h
  obtain ⟨hmoff, hmlen⟩ := nodeSpan_leaf_nodeMeta_eq h .seeds w base u
  have hvp : coreStreamCut h CoreRegion.valStore.toFin.val +
      (canonicalSchedule h).rootValPoolCap * Nat.clog 2 (canonicalSchedule h).valBound =
      payloadBaseOffOf h := rootPoolVal_add_eq h
  refine treeMemRep_of_node_slots hU hrep0 hclmul (canonicalSchedule h).two_le_depth le_rfl u
    (fun f => f = .nodeMeta ∨ f = .spillHdr ∨ f = .payload) (fun o hwf hd => ?_)
    rfl rfl rfl (fun _ _ _ _ _ => rfl) (fun v hne => Function.update_of_ne (hne rfl) _ _)
    (fun hlt => (Nat.lt_irrefl _ hlt).elim) (fun _ hVw h0 hk => ?_) fun hd2 => ?_
  · rcases hwf with hlo | hhi
    · have d2 := hd .spillHdr (Or.inr (Or.inl rfl))
      simp only [nodeSpanWith, Nat.lt_irrefl, ↓reduceIte] at d2
      exact hpre_r o 1 hlo (by simpa only [hmoff, hmlen] using hd .nodeMeta (Or.inl rfl)) d2
    · have d3 := hd .payload (Or.inr (Or.inr rfl))
      refine hpost_r o 1 hhi ?_
      simp only [nodeSpanWith, ite_eq_right (Nat.lt_irrefl _), leafSlotsBitOff,
        TreeLayout.leafStageEnv, canonicalTreeLayout, canonicalMinimapEnv,
        leafSlotsBaseOffOf] at d3 ⊢
      omega
  · obtain ⟨hwf, hsb, hsp, hsl⟩ :=
      (splitLeafRep_core_iff h hU hVw le_rfl u scheme ln'.toFixedEncoded mem₂).mp hsplit
    simp only [TreeSchedule.TreeState.updateLeaf, Function.update_self]
    refine ⟨?_, hwf, hsb, hsp, hsl, ?_, ?_⟩ <;>
      simp only [hseed_ln, hwait_ln, hk .seed (by decide), hk .sub3Seed (by decide),
        hk .wait (by decide)] <;>
      first | exact h0.seed_eq | exact h0.sub3Seed_eq | exact h0.waitRep
  · have r := canonical_region_order h
    obtain ⟨hsub_lo, hsub_hi, _⟩ := leaf_hdr_bounds (w := w) (base := base) h u
    have hsub_r (o wd : ℕ) (hb : o + wd ≤ leafSpillHdrBaseOffOf P) hd :=
      hpre_r o wd (hb.trans r.lsh_lt_wth.le) hd (Or.inl (hb.trans (Nat.le_add_right _ _)))
    have hpre_s3 (o wd : ℕ) (hb : o + wd ≤ sub3BaseOffOf P) :=
      hsub_r o wd (hb.trans (r.s3_l2.trans r.l2_lsh)) (Or.inl (hb.trans hsub_lo))
    refine treeMemRep_of_preserved_prefix hU hrep0 (st.seeds_updateLeaf_of_seed_eq u ln' hseed_ln)
      rfl hclmul (fun o wd hb => hpre_s3 o wd (hb.trans (r.alt_w.trans (r.w_m.trans r.m_s3))))
      (fun _ => by omega) (root_and_pot_congr hrep0.rootRep fun o wd ha hb =>
        hpost_r o wd ha (Or.inl ((hb.trans r.pay_sl).trans (Nat.le_add_right _ _)))).1
      (fun _ _ _ => by omega) (waitRep_congr_all hrep0 (fun j h2 hj v => ?_)
        fun o wd _ hb => hpre_s3 o wd (hb.trans r.m_s3)) fun v => ?_
    · obtain rfl : j = (canonicalSchedule h).depth := by omega
      rcases eq_or_ne v u with rfl | hvu
      · simp only [TreeSchedule.TreeState.nodeWait_depth, TreeSchedule.TreeState.updateLeaf,
          Function.update_self, hwait_ln]
      · exact st.nodeWait_updateLeaf_other u ln' h2 hj v fun _ => hvu
    · rcases eq_or_ne v u with rfl | hvu
      · simpa only [TreeSchedule.TreeState.updateLeaf, Function.update_self] using hsplit
      · obtain ⟨_, hvs_hi, hvsp⟩ := leaf_hdr_bounds (w := w) (base := base) h v
        simp only [TreeSchedule.TreeState.updateLeaf, Function.update_of_ne hvu]
        exact splitLeaf_congr (hrep0.leavesRep v) (hsub_r _ _ hvs_hi (leafSub_disj h hvu))
          (hpre_r _ _ hvsp (Or.inr (hsub_hi.trans (Nat.le_add_right _ _)))
            (same_level_slot_disj (leafSpillHdrBaseOffOf P) (leafSpillHdrBitsOf P)
              (Fin.val_ne_of_ne hvu) le_rfl le_rfl))
          fun o wd ha hb => hpost_r o wd
            ((r.fbo_pay.trans r.pay_sl).trans ((Nat.le_add_right _ _).trans ha))
            (same_level_slot_disj (leafSlotsBaseOffOf h)
              (leafN P * Spillover.memBits (leafX P) (leafN P)) (Fin.val_ne_of_ne hvu) ha hb)

/-- Shared postcondition for pre-workspace canonical updates transitioning from `s₁` to `t` against
the pre-update memory `mem₀`, restoring `TreeMemRep` for `st'` and preserving `rootForestPot` and
bitstream slices at or above `workTmpHdrOffOf`. -/
structure PreWorkUpdatePost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base padCard : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st' : (canonicalSchedule h).TreeState) (mem₀ : ℕ → ℕ) (s₁ t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₁`. -/
  frontier_eq : t.frontier = s₁.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Canonical tree memory representation holds for the updated state `st'`. -/
  rep : TreeMemRep h w base scheme st' padCard t.mem
  /-- Root-forest potential matches the pre-update memory `mem₀`. -/
  pot_eq : rootForestPot (canonicalTreeLayout h w base).fe t.mem =
    rootForestPot (canonicalTreeLayout h w base).fe mem₀
  /-- Every bitstream slice starting at or above `workTmpHdrOffOf` (including `workPathOffOf`) is
  unchanged from `s₁.mem`. -/
  post_work : ∀ off width, workTmpHdrOffOf (canonicalSchedule h) ≤ off →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w t.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s₁.mem

/-- Canonical specification for `Layout.commitLeafHdrGenProg (tl.leafStageEnv, u.val)`: commits the
staged header of `ln'.toFixedEncoded` from `workTmpHdrOff` back into `leafSubBitOff` and
`leafSpillHdrBitOff`, establishing `CommitLeafHdrPre` and a cost-`12` `Memory.FramedTriple`
confined to `[tl.mm.streamBase, tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)`. Requires
`s₁.mem` to agree with `mem₀` only outside `[workTmpHdrOff, forestBitOffOf P)` and leaf `u`'s two
split-header and spillover-slot slices, allowing workspace mutations (and changes to the
overwritten split-header slices) between `mem₀` and `s₁`. -/
theorem commitLeaf_canonical_spec
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem₀ : ℕ → ℕ} {s₁ : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr1 : base + totalSpaceWords h w ≤ s₁.frontier)
    (hwf1 : Memory.WellFormed w s₁)
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hclmul1 : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s₁.mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (ln' : (canonicalSchedule h).LeafNode)
    (hseed_ln : ln'.leafMeta.seed = (st.leaves u).leafMeta.seed)
    (hwait_ln : ln'.leafMeta.wait = (st.leaves u).leafMeta.wait)
    (hleaf1 : LeafMinimapRep (canonicalTreeLayout h w base).mm
      (canonicalTreeLayout h w base).sp.memBits
      ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth * (canonicalSchedule h).valBound)
      scheme
      ⟨(canonicalTreeLayout h w base).wl.workTmpHdrOff,
        leafSlotsBitOff (canonicalTreeLayout h w base).leafStageEnv
          (canonicalTreeLayout h w base).sp.memBits u.val⟩
      ln'.toFixedEncoded s₁.mem)
    (hframe1 : ∀ off width,
      (off + width ≤ (canonicalTreeLayout h w base).wl.workTmpHdrOff ∨
        forestBitOffOf (canonicalSchedule h) ≤ off) →
      (off + width ≤ leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val ∨
        leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val +
          leafSubBitsOf (canonicalSchedule h) ≤ off) →
      (off + width ≤ leafSpillHdrBitOff (canonicalTreeLayout h w base).leafStageEnv u.val ∨
        leafSpillHdrBitOff (canonicalTreeLayout h w base).leafStageEnv u.val +
          leafSpillHdrBitsOf (canonicalSchedule h) ≤ off) →
      (off + width ≤ leafSlotsBitOff (canonicalTreeLayout h w base).leafStageEnv
          (canonicalTreeLayout h w base).sp.memBits u.val ∨
        leafSlotsBitOff (canonicalTreeLayout h w base).leafStageEnv
          (canonicalTreeLayout h w base).sp.memBits u.val +
          (canonicalTreeLayout h w base).mm.nLeaf *
            (canonicalTreeLayout h w base).sp.memBits ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s₁.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    CommitLeafHdrPre w (tl.leafStageEnv, u.val) s₁ ∧
    Memory.FramedTriple w s₁ (commitLeafHdrGenProg (tl.leafStageEnv, u.val)) 12
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ t => PreWorkUpdatePost h w base padCard scheme (st.updateLeaf u ln') mem₀ s₁ t := by
  intro P tl
  have r := canonical_region_order h
  obtain ⟨hsub_lo, hsub_hi, hsp_u⟩ := leaf_hdr_bounds (w := w) (base := base) h u
  have hsub_w := hsub_hi.trans r.lsh_lt_wth.le
  have hw_f : workTmpHdrOffOf P ≤ forestBitOffOf P := (Nat.le_add_right _ _).trans r.wth_fbo.le
  have hwth_slu : workTmpHdrOffOf P ≤ leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val :=
    hw_f.trans (r.fbo_pay.trans (r.pay_sl.trans (Nat.le_add_right _ _)))
  have hpre1 (o wd : ℕ) (hb : o + wd ≤ workTmpHdrOffOf P) d1 d2 :=
    hframe1 o wd (Or.inl hb) d1 d2 (Or.inl (hb.trans hwth_slu))
  have htab1 := hrep0.mmTabRep.congr fun _ _ _ hb =>
    let hs3 := hb.trans (r.lkp_alt.trans (r.alt_w.trans (r.w_m.trans r.m_s3)))
    let hlsh := hs3.trans (r.s3_l2.trans r.l2_lsh)
    hpre1 _ _ (hlsh.trans r.lsh_lt_wth.le) (Or.inl (hs3.trans hsub_lo))
      (Or.inl (hlsh.trans (Nat.le_add_right _ _)))
  have hrdy := canonical_seedEvalReady_forest h hU hfr1 hclmul1
  have hsb_w := (canonicalMinimapReplaceLayout_valid h hU tl.mm.streamBase).subBits_le_w
  obtain ⟨hsp_w, hsub_e, hsp_e, hte, hlp⟩ := canonical_leaf_stage_bounds (base := base) h hU s₁ u
  refine ⟨⟨forestBitOffOf P, rfl, hsb_w, hsp_w, htab1.hdrBits_le_w, hlp, hsub_e, hsp_e, hte,
      r.wth_fbo, le_of_le_of_eq (Nat.pow_pos htab1.spillRadix_pos)
        (htab1.powK_eq _ le_rfl).symm, hrdy.hfit_tb, hrdy.hfr_st⟩, ?_⟩
  have hft := commitLeafHdrGenProg_minimapToSplit_framedTriple (w := w) (ls := tl.leafStageEnv)
    (u := u.val) (totalBits := forestBitOffOf P) (Q := P.quotUniv P.depth) (V := P.valBound)
    rfl hwf1 htab1 hsb_w hsp_w ((Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _))
    ((Nat.le_pow_clog Nat.one_lt_two _).trans (Nat.pow_le_pow_right Nat.two_pos (le_max_right 1 _)))
    hleaf1 (Or.inl (hsub_hi.trans (Nat.le_add_right _ _)))
    (Or.inl (hsub_w.trans hwth_slu)) (Or.inl (hsp_u.trans hwth_slu))
    ((Nat.le_add_right _ _).trans_lt hsub_e) ((Nat.le_add_right _ _).trans_lt hsp_e)
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans_lt hte)
    ((Nat.le_add_right _ _).trans_lt r.wth_fbo) hrdy.hfr_st
  refine ((hft.wellFormed hwf1).frame_mem (D := Set.Ico tl.dfs.sc.clmulBase tl.mm.streamBase)
    (R := ClmulTabRep tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w) hclmul1
    (fun _ _ heq hc => hc.congr (Nat.zero_lt_of_lt hrdy.h2bTri_lt)
      fun a ha1 ha2 => (heq a ⟨ha1, ha2⟩).symm)
    (Set.disjoint_left.mpr fun _ hs hd => Nat.not_le.mpr hd.2 hs.1)
    (fun _ hd => hd.2.trans_le hrdy.hfr_cl)).mono le_rfl
    fun _ t ⟨⟨⟨hfr2, hsplit, hdisj2⟩, hwf2⟩, hcl2⟩ => ?_
  have hpost_w (o wd : ℕ) (ha : workTmpHdrOffOf P ≤ o) :=
    hdisj2 o wd (Or.inr (hsub_w.trans ha)) (Or.inr (hsp_u.trans ha))
  obtain ⟨hrep', hpot'⟩ := treeMemRep_of_leaf_write hU hrep0 hcl2 u ln' hseed_ln hwait_ln hsplit
    (fun o wd hb d1 d2 => (hdisj2 o wd d1 d2).trans (hpre1 o wd hb d1 d2))
    (fun o wd ha ds => (hpost_w o wd (hw_f.trans ha)).trans (hframe1 o wd (Or.inr ha)
      (Or.inr (hsub_w.trans (hw_f.trans ha))) (Or.inr (hsp_u.trans (hw_f.trans ha))) ds))
  exact ⟨hfr2, hwf2, hrep', hpot', hpost_w⟩

/-! ## Section 2: Single-Region Write-Frame Theorems -/

/-- Preserve `TreeMemRep` across a single-root mutation at `u₁` confined to
`[tl.fe.forestBitOff, tl.fe.forestBitOff + rootForestBits tl.fe)` when `rn'` preserves `u₁`'s hash
seed and `ClmulTabRep` holds on `mem'`. -/
theorem treeMemRep_of_root_write
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (rn' : (canonicalSchedule h).RootNode)
    (hseed_rn : rn'.seed = (st.roots u₁).seed)
    (hroot' : RootStorageRep h (canonicalTreeLayout h w base).fe
      (Function.update (fun v => (st.roots v).table) u₁ rn'.table) mem')
    (hframe : ∀ off width,
      (off + width ≤ (canonicalTreeLayout h w base).fe.forestBitOff ∨
        (canonicalTreeLayout h w base).fe.forestBitOff +
          rootForestBits (canonicalTreeLayout h w base).fe ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    TreeMemRep h w base scheme (st.updateRoot u₁ rn') padCard mem' := by
  have hrt_eq : (fun v => ((st.updateRoot u₁ rn').roots v).table) =
      Function.update (fun v => (st.roots v).table) u₁ rn'.table :=
    funext fun v => by
      rcases eq_or_ne v u₁ with rfl | hv
      · simp only [TreeSchedule.TreeState.updateRoot, Function.update_self]
      · simp only [TreeSchedule.TreeState.updateRoot, Function.update_of_ne hv]
  by_cases hV : (canonicalSchedule h).depth = 2 → V ≤ 2 ^ w
  · let F : StoreFootprint CoreRegion := ⟨fun rg => Set.ofPred fun i =>
      rg ∈ nonRepStreamRegions ∨ rg = .rootMeta ∨ rg = .rootPoolDir ∨
        (rg = .valStore ∧ i ∈ (rootPoolValSpan h).bits), ∅⟩
    have hmod := coreModifies_of_readBitsAt (w := w) (fr := base + totalSpaceWords h w)
      (base := base) h F
      (fun _ _ hn => Set.mem_ofPred_eq.mpr (Or.inl (Set.mem_ofPred_eq.mpr
        (hn.elim Or.inl fun he => Or.inr (Or.inr (Or.inr he))))))
      fun rg j _ h26 hj hout => hframe _ 1 <| by
        rcases Nat.lt_or_ge rg.toFin.val 23 with h23 | h23
        · exact Or.inl (hj.trans_le (coreStreamCut_mono h h23))
        · by_cases he23 : rg.toFin.val = 23
          · exact (hout (Set.mem_ofPred_eq.mpr (Or.inr (Or.inl
              (CoreRegion.toFin_injective (Fin.ext he23)))))).elim
          by_cases he24 : rg.toFin.val = 24
          · exact (hout (Set.mem_ofPred_eq.mpr (Or.inr (Or.inr (Or.inl
              (CoreRegion.toFin_injective (Fin.ext he24))))))).elim
          have hvs : rg = .valStore :=
            CoreRegion.toFin_injective (Fin.ext (show rg.toFin.val = 25 by omega))
          have hnj : j ∉ (rootPoolValSpan h).bits := fun hb =>
            hout (Set.mem_ofPred_eq.mpr (Or.inr (Or.inr (Or.inr ⟨hvs, hb⟩))))
          have hvp : coreStreamCut h CoreRegion.valStore.toFin.val +
              (canonicalSchedule h).rootValPoolCap * Nat.clog 2 (canonicalSchedule h).valBound =
              payloadBaseOffOf h := rootPoolVal_add_eq h
          refine Or.inr (show payloadBaseOffOf h ≤ _ by
            rw [hvs]
            simp only [BitSpan.bits, rootPoolValSpan, Set.mem_Ico] at hnj
            omega)
    refine (treeMemRep_iff_treeStoreRep h hU hV le_rfl scheme (st.updateRoot u₁ rn') mem').mpr <|
      ((treeMemRep_iff_treeStoreRep h hU hV le_rfl scheme st mem₀).mp hrep0).of_rootForest_write
        (st' := st.updateRoot u₁ rn') hmod (fun _ => Set.notMem_empty _)
        (fun _ _ hi => Set.mem_ofPred_eq.mp hi) ((clmulRep_core_iff h hU le_rfl mem').mp hclmul)
        rfl rfl rfl rfl fun hsd =>
          (rootStorageRep_core_iff (base := base) h hU (val_le_of_rep hrep0 hV) le_rfl
            (st.updateRoot u₁ rn').roots mem' fun v => by
              rcases eq_or_ne v u₁ with rfl | hv
              · simp only [TreeSchedule.TreeState.updateRoot, Function.update_self]
                exact hseed_rn.trans (hsd _)
              · simp only [TreeSchedule.TreeState.updateRoot, Function.update_of_ne hv]
                exact hsd v).mp (hrt_eq.symm ▸ hroot')
  · have hd2 : (canonicalSchedule h).depth = 2 := by_contra fun hn => hV fun he => (hn he).elim
    have r := canonical_region_order h
    have hm_w := r.m_s3.trans (r.s3_l2.trans (r.l2_lsh.trans r.lsh_lt_wth.le))
    have hpre (o wd : ℕ) (hb : o + wd ≤ workTmpHdrOffOf (canonicalSchedule h)) :=
      hframe o wd (Or.inl (hb.trans ((Nat.le_add_right _ _).trans r.wth_fbo.le)))
    exact treeMemRep_of_preserved_prefix hU hrep0 (st.seeds_updateRoot_of_seed_eq u₁ rn' hseed_rn)
      rfl hclmul (fun o wd hb => hpre o wd (hb.trans (r.alt_w.trans (r.w_m.trans hm_w))))
      (fun _ => by omega) (hrt_eq.symm ▸ hroot') (fun _ _ _ => by omega)
      (waitRep_congr_all hrep0 (fun _ h2 hj v => st.nodeWait_updateRoot u₁ rn' h2 hj v)
        fun o wd _ hb => hpre o wd (hb.trans hm_w))
      (leavesRep_congr_all hrep0 (fun _ => rfl) (fun o wd _ hb => hpre o wd hb)
        fun o wd ha _ => hframe o wd (Or.inr (r.pay_sl.trans ha)))

/-- Preserve `TreeMemRep` and `rootForestPot` across a metadata-and-payload mutation of inner node
`(ℓ, u)` (`2 ≤ ℓ < depth`) when `nd'` keeps `seed` and `wait`, and `ClmulTabRep` holds on `mem'`. -/
theorem treeMemRep_of_inner_write
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (nd' : (canonicalSchedule h).InnerNode ℓ)
    (hseed_nd : nd'.seed = (st.inner ℓ h2 hlt u).seed)
    (hwait_nd : nd'.wait = (st.inner ℓ h2 hlt u).wait)
    (hinner_self : InnerTableRep
      (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
      ((canonicalSchedule h).quotUniv ℓ) (canonicalSchedule h).valBound nd'.table mem')
    (hframe : ∀ off width,
      let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase ℓ u.val
      (off + width ≤ ie.metaBitOff ∨ ie.metaBitOff + innerMetaBits ie ≤ off) →
      (off + width ≤ ie.payloadBitOff ∨ ie.payloadBitOff + innerPayloadBits ie ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    TreeMemRep h w base scheme (st.updateInner ℓ h2 hlt u nd') padCard mem' ∧
    rootForestPot (canonicalTreeLayout h w base).fe mem' =
      rootForestPot (canonicalTreeLayout h w base).fe mem₀ := by
  obtain ⟨hmoff, hmlen⟩ := nodeSpan_inner_nodeMeta_eq h .seeds w
    (canonicalTreeLayout h w base).mm.streamBase hlt u.val
  have hvp : coreStreamCut h CoreRegion.valStore.toFin.val +
      (canonicalSchedule h).rootValPoolCap * Nat.clog 2 (canonicalSchedule h).valBound =
      payloadBaseOffOf h := rootPoolVal_add_eq h
  obtain ⟨hmt, hqw, hvw, hq, hv⟩ :=
    (innerTableRep_core_iff h h2 hlt u le_rfl nd'.table mem').mp hinner_self
  refine treeMemRep_of_node_slots hU hrep0 hclmul h2 hlt.le u
    (fun f => f = .nodeMeta ∨ f = .payload)
    (fun o _ hd => by
      have dm := hd .nodeMeta (Or.inl rfl)
      simp only [hmoff, hmlen] at dm
      refine hframe o 1 dm ?_
      have dp := hd .payload (Or.inr rfl)
      simp only [nodeSpanWith, ite_eq_left hlt, nodeInnerTableEnv, innerPayloadBits,
        innerSlotBits] at dp ⊢
      omega)
    rfl rfl rfl (fun _ h2j hltj v hne => st.inner_updateInner_of_ne h2 hlt u nd' h2j hltj v hne)
    (fun _ _ => rfl) (fun _ h0 hk => ?_) (fun he => (Nat.ne_of_lt hlt he).elim)
    (fun _ => by omega)
  rw [st.inner_updateInner_self]
  refine ⟨?_, hmt, hqw, hvw, hq, hv, ?_, ?_⟩ <;>
    simp only [hseed_nd, hwait_nd, hk .seed (by decide), hk .sub3Seed (by decide),
      hk .wait (by decide)] <;>
    first | exact h0.seed_eq | exact h0.sub3Seed_eq | exact h0.waitRep

/-- Preserve `TreeMemRep` and `rootForestPot` across a waiting-list mutation at node `(ℓ, u)`
(`2 ≤ ℓ ≤ depth`) when `st'` preserves `seeds`, `sentCount`, `roots`, inner `table`s, leaf
`toFixedEncoded`s, and all other `nodeWait`s, and `ClmulTabRep` holds on `mem'`. -/
theorem treeMemRep_of_wait_write
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ))
    (hseeds : st'.seeds = st.seeds)
    (hsc : st'.sentCount = st.sentCount)
    (hroots : st'.roots = st.roots)
    (hinner_tbl : ∀ (j : ℕ) (h2j : 2 ≤ j) (hltj : j < (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (st'.inner j h2j hltj v).table = (st.inner j h2j hltj v).table)
    (hleaves_enc : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      (st'.leaves v).toFixedEncoded = (st.leaves v).toFixedEncoded)
    (hwait_self : WaitingListRep
      (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
      (st'.nodeWait ℓ h2 hℓ u) mem')
    (hwait_other : ∀ (j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (∀ heq : j = ℓ, heq ▸ v ≠ u) →
      st'.nodeWait j h2j hj v = st.nodeWait j h2j hj v)
    (hframe : ∀ off width,
      (off + width ≤
          (nodeWaitEnv (canonicalSchedule h) w
            (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).waitBitOff ∨
        (nodeWaitEnv (canonicalSchedule h) w
            (canonicalTreeLayout h w base).mm.streamBase ℓ u.val).waitBitOff +
          waitSliceBits
            (nodeWaitEnv (canonicalSchedule h) w
              (canonicalTreeLayout h w base).mm.streamBase ℓ u.val) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    TreeMemRep h w base scheme st' padCard mem' ∧
    rootForestPot (canonicalTreeLayout h w base).fe mem' =
      rootForestPot (canonicalTreeLayout h w base).fe mem₀ := by
  let P := canonicalSchedule h
  have hsd_in (j h2j hltj v) : (st'.inner j h2j hltj v).seed = (st.inner j h2j hltj v).seed :=
    (st'.seeds_inner h2j hltj hltj.le v).symm.trans
      (hseeds.symm ▸ st.seeds_inner h2j hltj hltj.le v)
  have hsd_lf (v) : (st'.leaves v).leafMeta.seed = (st.leaves v).leafMeta.seed :=
    (st'.seeds_depth le_rfl v).symm.trans (hseeds.symm ▸ st.seeds_depth le_rfl v)
  refine treeMemRep_of_node_slots hU hrep0 hclmul h2 hℓ u (· = .wait)
    (fun o _ hd => hframe o 1 <| by
      have dw := hd .wait rfl
      simp only [nodeSpanWith, nodeWaitEnv, waitBaseOffOf, waitSliceBits, nodeWaitSliceBits,
        show coreStreamCut h CoreRegion.wait.toFin.val =
          waitRegionOffOf (canonicalSchedule h) from rfl] at dw ⊢
      omega)
    ((st'.seeds_zero (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩).symm.trans
      (hseeds.symm ▸ st.seeds_zero (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)) hsc hroots
    (fun j h2j hltj v hne => by
      apply congr (congr (congrArg (@TreeSchedule.InnerNode.mk P j) (hsd_in j h2j hltj v))
        ((st'.nodeWait_inner h2j hltj hltj.le v).symm.trans
          ((hwait_other j h2j hltj.le v hne).trans (st.nodeWait_inner h2j hltj hltj.le v))))
        (hinner_tbl j h2j hltj v))
    (fun v hne => by
      apply congr (congr (congrArg (TreeSchedule.LeafNode.ofFixedEncoded P) (hsd_lf v))
        ((st'.nodeWait_depth P.two_le_depth le_rfl v).symm.trans
          ((hwait_other P.depth P.two_le_depth le_rfl v hne).trans
            (st.nodeWait_depth P.two_le_depth le_rfl v)))) (hleaves_enc v))
    (fun hlt h0 hk => ?_) (fun heq _ h0 hk => ?_) fun hd2 => ?_
  · refine ⟨?_, ?_, h0.quotBits_le_w, h0.valBits_le_w, ?_, ?_, ?_,
      (waitRep_core_iff h h2 hℓ u le_rfl _ mem').mp (st'.nodeWait_inner h2 hlt hℓ u ▸ hwait_self)⟩
      <;> simp only [hsd_in ℓ h2 hlt u, hinner_tbl ℓ h2 hlt u, hk .seed (by decide),
        hk .nodeMeta (by decide), hk .payload (by decide), hk .sub3Seed (by decide)]
      <;> (first | exact h0.seed_eq | exact h0.metaRep | exact h0.quot_eq | exact h0.val_eq
                 | exact h0.sub3Seed_eq)
  · subst heq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
      (waitRep_core_iff h h2 hℓ u le_rfl _ mem').mp (st'.nodeWait_depth h2 hℓ u ▸ hwait_self)⟩
      <;> simp only [hsd_lf u, hleaves_enc u, hk .seed (by decide), hk .nodeMeta (by decide),
        hk .spillHdr (by decide), hk .payload (by decide), hk .sub3Seed (by decide)]
      <;> (first | exact h0.seed_eq | exact h0.wf | exact h0.sub_eq | exact h0.spill_eq
                 | exact h0.slots_eq | exact h0.sub3Seed_eq)
  · have r := canonical_region_order h
    have hm_fbo : metaRegionOffOf P ≤ forestBitOffOf P := r.m_s3.trans (r.s3_l2.trans
      (r.l2_lsh.trans (r.lsh_lt_wth.le.trans ((Nat.le_add_right _ _).trans r.wth_fbo.le))))
    obtain ⟨hw_lo, hw_hi⟩ :=
      waitSlice_bounds_canonical P w (canonicalTreeLayout h w base).mm.streamBase ℓ h2 hℓ u
    have hpost (o wd : ℕ) (ha : metaRegionOffOf P ≤ o) := hframe o wd (Or.inr (hw_hi.trans ha))
    refine treeMemRep_of_preserved_prefix hU hrep0 hseeds hsc hclmul
      (fun o wd hb => hframe o wd (Or.inl ((hb.trans r.alt_w).trans hw_lo)))
      (fun _ => by omega) (hroots.symm ▸ (root_and_pot_congr hrep0.rootRep
        fun o wd ha _ => hpost o wd (hm_fbo.trans ha)).1)
      (fun _ _ _ => by omega) (fun j h2j hj v => ?_)
      (leavesRep_congr_all hrep0 hleaves_enc (fun o wd ha _ => hpost o wd (r.m_s3.trans ha))
        fun o wd ha _ => hpost o wd ((hm_fbo.trans (r.fbo_pay.trans r.pay_sl)).trans ha))
    obtain rfl : j = ℓ := by omega
    rcases eq_or_ne v u with rfl | hvu
    · exact hwait_self
    · rw [hwait_other _ h2j hj v fun _ => hvu]
      exact (hrep0.waitRep _ h2j hj v).congr fun o wd ha hb => hframe o wd
        (same_level_slot_disj (waitBaseOffOf P _) (nodeWaitSliceBits P _)
          (Fin.val_ne_of_ne hvu) ha hb)

/-! ## Section 3: Non-Vacuity Check -/

/-- Closed `ValidRegime` witness at `U = 2 ^ w` with `3 ≤ (canonicalSchedule h).depth` (reusing
`Ops.exists_validRegime_three_le_depth`) unconditionally instantiating
`Ops.waitSlice_bounds_canonical` at level `2` and `Ops.canonical_leaf_stage_bounds` at leaf `0`,
plus a stage-then-commit instantiation of `commitLeaf_canonical_spec` and identity-update
instantiations of `treeMemRep_of_root_write`, `treeMemRep_of_inner_write` (at level `2`),
and `treeMemRep_of_wait_write` conditional on `TreeMemRep` (whose initialization is deferred under
`#5349`). -/
private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1)
        (h3 : 3 ≤ (canonicalSchedule h).depth),
      U ≤ 2 ^ w ∧
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let we := nodeWaitEnv P w tl.mm.streamBase 2 0
      waitRegionOffOf P ≤ we.waitBitOff ∧
      we.waitBitOff + waitSliceBits we ≤ metaRegionOffOf P ∧
      (∀ s : Memory.State, LeafSubBitOffPre w (tl.leafStageEnv, 0) s) ∧
      (∀ scheme st padCard (s : Memory.State),
        0 + totalSpaceWords h w ≤ s.frontier → Memory.WellFormed w s →
        TreeMemRep h w 0 scheme st padCard s.mem →
        let u₁ : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
        let u₂ : Fin (P.numNodes 2) := ⟨0, P.numNodes_pos 2⟩
        let u : Fin (P.numNodes P.depth) := ⟨0, P.numNodes_pos P.depth⟩
        let s₁ := (Memory.spec 0).clientState s (stageLeafHdrGenProg (tl.leafStageEnv, u.val))
        TreeMemRep h w 0 scheme (st.updateRoot u₁ (st.roots u₁)) padCard s.mem ∧
        (TreeMemRep h w 0 scheme
            (st.updateInner 2 le_rfl h3 u₂ (st.inner 2 le_rfl h3 u₂)) padCard s.mem ∧
          rootForestPot tl.fe s.mem = rootForestPot tl.fe s.mem) ∧
        (TreeMemRep h w 0 scheme st padCard s.mem ∧
          rootForestPot tl.fe s.mem = rootForestPot tl.fe s.mem) ∧
        CommitLeafHdrPre w (tl.leafStageEnv, u.val) s₁ ∧
        Memory.FramedTriple w s₁ (commitLeafHdrGenProg (tl.leafStageEnv, u.val)) 12
          (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
          fun _ t => PreWorkUpdatePost h w 0 padCard scheme
            (st.updateLeaf u (st.leaves u)) s₁.mem s₁ t) := by
  obtain ⟨L, hreg, h3⟩ := exists_validRegime_three_le_depth
  let P := canonicalSchedule hreg
  let tl := canonicalTreeLayout hreg (2 * L) 0
  let u₂ : Fin (P.numNodes 2) := ⟨0, P.numNodes_pos 2⟩
  let u : Fin (P.numNodes P.depth) := ⟨0, P.numNodes_pos P.depth⟩
  obtain ⟨hw_lo, hw_hi⟩ :=
    waitSlice_bounds_canonical P (2 * L) tl.mm.streamBase 2 le_rfl P.two_le_depth u₂
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, 2 * L, hreg, h3, le_rfl, hw_lo, hw_hi,
    fun s => ?_, fun scheme st padCard s hfr hwf hrep => ?_⟩
  · obtain ⟨_, _, _, _, hlp⟩ := canonical_leaf_stage_bounds (w := 2 * L) (base := 0) hreg le_rfl s u
    exact hlp
  · let u₁ : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
    obtain ⟨_, _, _, hfr1, hwf1, hrep1, hleaf1, _, _⟩ :=
      stageLeaf_canonical_spec le_rfl hfr hwf hrep u
    exact ⟨treeMemRep_of_root_write le_rfl hrep hrep.clmulRep u₁ (st.roots u₁) rfl
        (by
          rw [Function.update_eq_self u₁ (fun v => (st.roots v).table)]
          exact hrep.rootRep) (fun _ _ _ => rfl),
      treeMemRep_of_inner_write le_rfl hrep hrep.clmulRep le_rfl h3 u₂
        (st.inner 2 le_rfl h3 u₂) rfl rfl (hrep.innerRep 2 le_rfl h3 u₂) (fun _ _ _ _ => rfl),
      treeMemRep_of_wait_write le_rfl hrep hrep.clmulRep le_rfl P.two_le_depth u₂
        rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ => rfl)
        (hrep.waitRep 2 le_rfl P.two_le_depth u₂) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl),
      commitLeaf_canonical_spec le_rfl (hfr.trans_eq hfr1.symm) hwf1 hrep1 hrep1.clmulRep u
        (st.leaves u) rfl rfl hleaf1 (fun _ _ _ _ _ _ => rfl)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps

end
