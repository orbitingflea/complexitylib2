/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass2Prep
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Realize
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.StoreTriple
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.RegisterReduce.Basis
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.RealizeStore

/-!
# Five-Word Multi-Port Pass-2 Relocation and End-to-End Flat Compilation

Original formalization infrastructure for the subconstant-redundancy dynamic dictionary
([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Algorithm 4 (`Rehash`) in Section 5.5). Replaces the
`36`-word `Pass2RelocateInput` parameter record of `Pass2Prep.pass2RelocateProg` with a `5`-word
`Pass2Args` record (`lvl0`, `rootU1`, `subRoot`, `len`, `freshValLow`) by loading the remaining
`31` static `base = 0` layout words from slots `2..32` of the read-only `CorePort.cfg` port and
running `pass2RelocateProg` on `CorePort.core` via `Store.onPort`:

1. **Multi-port program and realization**: `pass2Relocate` is a `Store.Prog coreSig Unit`
   certified uniformly with zero local work by `realizes_pass2Relocate` (`Store.Realizes` on
   `Basis.exact`), using `realize` (`CslibFrontier.Tactic.RealizeStore`) to compose a
   `31`-word constant-offset `cfg` loader (`2` instructions per word, `0` extra scratch) with
   `realizesBounded_pass2Relocate`.
2. **Framed store triple**: `pass2Relocate_storeTriple` discharges `Pass2RelocateStorePre` and
   proves `Store.StoreTriple` within `79 + 80 * 2 ^ (P.idBits a.lvl0 / 4) + 886 * a.len` store
   operations under `StoreFootprint.only {.core}`, preserving `cfg`, the appended radix-scratch
   suffix `[totalSpaceWords h w, (s .core).frontier)`, and establishing `Pass2RelocatePost`.
3. **End-to-end flat Word-RAM compilation**: `exists_pass2Relocate_flat` compiles the uniform
   `coreSig` emitter through `Layout.compileCoreToFlat` (`Code.mapPort` + `packWithHeaderAt` +
   `Code.toFlat`), prepending three flat instructions that load `w` from `cfg` slot `2` at
   `base + 8` into `rg.rW` (so callers need not pre-load `w` into `rg.rW`, and `¬ReadsWidth`
   holds). It proves `ExecBounded w L` in at most
   `29 + 3 * (C * (80 + 80 * 2 ^ (P.idBits a.lvl0 / 4) + 886 * a.len))` steps,
   `Modifies (Finset.range L)`, `[0, base)` and header preservation, verbatim preservation of `cfg`
   and all five global-rehash bridge ports, preservation of the appended radix-scratch suffix,
   `Pass2RelocatePost` on `core`, and preservation of all flat registers outside
   `Set.range (rg.rm ∘ rg.pack.slot)` other than `rg.rW`.

A closing unconditional `private example` built from `SubtreeHarvest.exists_canonical_desc_witness`
exercises `exists_pass2Relocate_flat` at the weak boundary `U = V = 2 ^ w` and runtime offset
`base = 2` (`len = 0`, `rW` initialized to `0`), together with `fullSpaceWords_le`,
`coreRadixBases_valid`, and sentinel preservation across `[0, 2)`, cell `L`, `cfg` slots `0..1`
(`2 ^ w - 1`), and all five bridge ports.

## Main definitions

* `Pass2Args`, `encPass2Args`: `5`-word runtime argument record
  `(lvl0, rootU1, subRoot, len, freshValLow)` and its faithful register encoding.
* `pass2Relocate`, `Pass2RelocateStorePre`: two-port `Store.Prog coreSig Unit` loading `31`
  configuration words from `CorePort.cfg` and invoking `pass2RelocateProg` via `Store.onPort`,
  with its non-exposed safety domain.
* `Pass2CoreReady`: bundled canonical preconditions for `pass2Relocate` on `CorePort.core` at
  `base = 0` (shared by `pass2Relocate_storeTriple` and `exists_pass2Relocate_flat`).

## Main results

* `realizes_pass2Relocate`: uniform parameter-free `Store.Realizes coreSig .exact` certificate
  (`work = 0`) for `pass2Relocate`.
* `pass2Relocate_storeTriple`: canonical `Pass2RelocateStorePre` and `Store.StoreTriple`
  (`≤ 79 + 80 * 2 ^ qB + 886 * len` store operations) with `cfg` and radix-scratch preservation.
* `exists_pass2Relocate_flat`: uniform parameter-free flat `Cslib.WordRAM.Code .exact` emitter
  satisfying `¬ReadsWidth`, `ExecBounded w L`, `Modifies (Finset.range L)`, `[0, base)` and header
  framing, `cfg` and five-bridge-port preservation, and `Pass2RelocatePost`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (CodeExecPeak HasPackHeaderAt ofMem_bounded packOffset)
open Cslib.WordRAM.RegisterReduce (addOp addOp_not_readsWidth eval_addOp exactAdditiveSimExact)
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

/-! ## Section 1: Five-Word Arguments and Constant-Offset `cfg` Loader -/

/-- Five-word runtime argument record for `pass2Relocate`, replacing the `36`-word
`Pass2RelocateInput` once the `31` static layout words live in read-only `CorePort.cfg`. -/
structure Pass2Args where
  /-- Subtree root level `1 ≤ lvl0 ≤ depth`. -/
  lvl0 : ℕ
  /-- Owning level-1 root index `u₁`. -/
  rootU1 : ℕ
  /-- Subtree root node index `u₀` at level `lvl0`. -/
  subRoot : ℕ
  /-- Number of items `len` to relocate. -/
  len : ℕ
  /-- Fresh-insert low-value payload `< 2 ^ valLowBitsOf h` for `oldCode = 0`. -/
  freshValLow : ℕ
  deriving DecidableEq

/-- Faithful `5`-word register encoding of `Pass2Args`. -/
word_enc_structure encPass2Args : Pass2Args where
  lvl0 : wordWords, rootU1 : wordWords, subRoot : wordWords,
  len : wordWords, freshValLow : wordWords

instance : WordEncoding Pass2Args := ⟨5, encPass2Args⟩

private def loadCfgSlice : (m : ℕ) → ℕ → Store.Prog coreSig (Fin m → ℕ)
  | 0, _ => pure Fin.elim0
  | m + 1, off => do
    let v ← Store.read .cfg off
    let rest ← loadCfgSlice m (off + 1)
    pure (Fin.cons v rest)

private theorem cons_cfg_eq (f : ℕ → ℕ) (m off : ℕ) :
    Fin.cons (f off) (fun i : Fin m => f (off + 1 + i.val)) =
      fun i : Fin (m + 1) => f (off + i.val) :=
  funext (Fin.cases (by simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero]) fun i => by
    simp only [Fin.cons_succ, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 i.val])

private theorem loadCfgSlice_run (m off : ℕ) (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientResult s (loadCfgSlice m off) =
      (fun i : Fin m => (s .cfg).mem (off + i.val)) ∧
    (Store.spec coreSig 0).clientState s (loadCfgSlice m off) = s ∧
    Store.cost (loadCfgSlice m off) s = m ∧
    ∀ t, Store.peak (loadCfgSlice m off) s t = (s t).frontier := by
  induction m generalizing off with
  | zero => exact ⟨funext fun i => i.elim0, rfl, rfl, fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨hr, hs, hc, hp⟩ := ih (off + 1)
    let k : (Fin m → ℕ) → Store.Prog coreSig (Fin (m + 1) → ℕ) :=
      fun rest => pure (Fin.cons ((s .cfg).mem off) rest)
    refine ⟨?_, ?_, ?_, fun t => ?_⟩
    · change (Store.spec coreSig 0).clientResult s (loadCfgSlice m (off + 1) >>= k) = _
      rw [StateTransitionSpec.clientResult_bind, hr]
      exact cons_cfg_eq (s .cfg).mem m off
    · change (Store.spec coreSig 0).clientState s (loadCfgSlice m (off + 1) >>= k) = s
      rw [StateTransitionSpec.clientState_bind, hs]
      rfl
    · change 1 + Store.cost ((loadCfgSlice m (off + 1)).bind k) s = m + 1
      rw [Store.cost_bind, hc]
      change 1 + (m + 0) = m + 1
      omega
    · change max (s t).frontier (Store.peak ((loadCfgSlice m (off + 1)).bind k) s t) =
        (s t).frontier
      rw [Store.peak_bind, hp t, hs]
      change max (s t).frontier (max (s t).frontier (s t).frontier) = (s t).frontier
      omega

private theorem loadCfgSlice_triple {w : ℕ} (m off : ℕ) (s : AddressSpaceStore CorePort)
    (hfr : off + m ≤ (s .cfg).frontier)
    (hfit : ∀ i < m, Fits w ((s .cfg).mem (off + i))) :
    Store.StoreTriple w s (loadCfgSlice m off) m (StoreFootprint.only ∅)
      fun c s' => c = (fun i : Fin m => (s .cfg).mem (off + i.val)) ∧ s' = s := by
  induction m generalizing off with
  | zero => exact Store.StoreTriple.pure ⟨funext fun i => i.elim0, rfl⟩
  | succ m ih =>
    refine Store.StoreTriple.read_bind (by omega)
      (by simpa only [Nat.add_zero] using hfit 0 (Nat.succ_pos m)) ?_
    exact Store.StoreTriple.bind
      (ih (off + 1) (by omega) fun i hi => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hfit (i + 1) (by omega))
      (fun rest s' ⟨hrest, hs'⟩ =>
        Store.StoreTriple.pure ⟨hrest ▸ cons_cfg_eq (s .cfg).mem m off, hs'⟩)
      (fun _ => Set.Subset.rfl) Set.Subset.rfl
      (fun _ => Set.Subset.rfl) Set.Subset.rfl (Nat.add_zero m).le

private def emitCfgSlice {r : ℕ} : (m : ℕ) → ℕ → (Fin m → Fin r) →
    Cslib.WordRAM.AddressSpace.Code coreSig .exact r
  | 0, _, _ => .skip
  | m + 1, off, dst =>
    .seq (.op (.const (dst 0) off)) <|
    .seq (.op (.load (dst 0) .cfg (dst 0)))
      (emitCfgSlice m (off + 1) (dst ∘ Fin.succ))

private theorem emitCfgSlice_not_readsWidth {r : ℕ} :
    ∀ (m off : ℕ) (dst : Fin m → Fin r), ¬(emitCfgSlice m off dst).ReadsWidth
  | 0, _, _ => Cslib.WordRAM.AddressSpace.Code.readsWidth_skip
  | m + 1, off, dst => by
    dsimp only [emitCfgSlice]
    simp only [Cslib.WordRAM.AddressSpace.Code.readsWidth_seq,
      Cslib.WordRAM.AddressSpace.Code.readsWidth_op, not_or]
    exact ⟨id, id, emitCfgSlice_not_readsWidth m (off + 1) (dst ∘ Fin.succ)⟩

private theorem emitCfgSlice_exec {r w : ℕ} :
    ∀ (m off : ℕ) (dst : Fin m → Fin r)
      (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
      Function.Injective dst → (∀ i < m, Fits w (off + i)) →
      (Store.spec coreSig w).ValidHistory x.addressSpaces
        ((Store.spec coreSig w).clientHistory x.addressSpaces (loadCfgSlice m off)) →
      ∃ y : Cslib.WordRAM.AddressSpace.Data CorePort r,
        CodeExecPeak w (emitCfgSlice m off dst) x
          (fun z pk => z = y ∧ ∀ t, pk t = (x.addressSpaces t).frontier) (2 * m) ∧
        y.addressSpaces = x.addressSpaces ∧
        (∀ i : Fin m, y.regs (dst i) = (x.addressSpaces .cfg).mem (off + i.val)) ∧
        ∀ j, (∀ i, dst i ≠ j) → y.regs j = x.regs j
  | 0, _, _, x, _, _, _ =>
    ⟨x, CodeExecPeak.skip ⟨rfl, fun _ => rfl⟩, rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | m + 1, off, dst, x, hdst, hoff, hv => by
    obtain ⟨⟨ha, hfv⟩, hv_tail⟩ := hv
    have hv_rec := ((Store.validHistory_bind w (loadCfgSlice m (off + 1)) _
      x.addressSpaces).mp hv_tail).1
    let x₁ := x.set (dst 0) off
    let x₂ := x₁.set (dst 0) ((x.addressSpaces .cfg).mem off)
    have hx₁r : x₁.regs (dst 0) = off := Function.update_self _ _ _
    have hx₁s : x₁.addressSpaces = x.addressSpaces := rfl
    have hld := CodeExecPeak.load (σ := coreSig) (B := .exact) (w := w) (x := x₁)
      (d := dst 0) (a := dst 0) (t := .cfg) (by rwa [hx₁r, hx₁s]) (by rwa [hx₁r, hx₁s])
    rw [hx₁r, hx₁s] at hld
    obtain ⟨y, hy, hys, hyout, hyfr⟩ := emitCfgSlice_exec m (off + 1) (dst ∘ Fin.succ) x₂
      (hdst.comp (Fin.succ_injective m))
      (fun i hi => by simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hoff (i + 1) (by omega))
      hv_rec
    refine ⟨y, ((CodeExecPeak.const (σ := coreSig) (B := .exact) (w := w) (x := x) (d := dst 0)
        (v := off) (hoff 0 (Nat.succ_pos m))).seq_eq_same
        (fun _ => le_rfl) (hld.seq_eq_same (fun _ => le_rfl) hy)).mono_bound (by omega),
      hys, ?_, ?_⟩
    · exact Fin.cases
        ((hyfr (dst 0) fun i he => Fin.succ_ne_zero i (hdst he)).trans
          (Function.update_self _ _ _))
        (fun i => (hyout i).trans (congrArg (x.addressSpaces .cfg).mem
          (show off + 1 + i.val = off + (i.val + 1) by omega)))
    · intro j hj
      exact (hyfr j fun i => hj i.succ).trans ((Function.update_of_ne (hj 0).symm _ _).trans
        (Function.update_of_ne (hj 0).symm _ _))

attribute [local irreducible] loadCfgSlice emitCfgSlice

private theorem realizes_loadCfgSlice (m off : ℕ) :
    Store.Realizes coreSig .exact (fun _ : Unit => loadCfgSlice (m + 1) off)
      (WordEncoding.encode (α := Unit)) (Function.Embedding.refl (Fin (m + 1) → ℕ))
      (fun w _ _ => Fits w (off + m)) (fun _ _ => 0) := by
  refine ⟨0, 2, fun _ tmp => emitCfgSlice (m + 1) off (tmp ∘ Fin.castAdd (0 + 1)),
    fun _ tmp hi _ => ⟨emitCfgSlice_not_readsWidth _ _ _,
      fun w _ x _ _ (hfit : Fits w (off + m)) hv => ?_⟩⟩
  obtain ⟨hr, hs, hc, hp⟩ := loadCfgSlice_run (m + 1) off x.addressSpaces
  obtain ⟨y, hy, hys, hyout, hyfr⟩ := emitCfgSlice_exec (w := w) (m + 1) off
    (tmp ∘ Fin.castAdd (0 + 1)) x (hi.comp (Fin.castAdd_injective _ _))
    (fun i hi' => by fits) hv
  exact ⟨y, CodeExecPeak.mono hy
      (fun _ _ ⟨hz, hpk⟩ => And.intro hz fun t => ((hpk t).trans (hp t).symm).le)
      (Nat.mul_le_mul_left 2 (hc.symm.le.trans (Nat.le_succ _))),
    hys.trans (hs.symm.trans (Store.clientState_width w (loadCfgSlice (m + 1) off) _).symm),
    fun i => (hyout i).trans (congrFun (hr.symm.trans
      (Store.clientResult_width w (loadCfgSlice (m + 1) off) _).symm) i),
    fun j hj => hyfr j fun i => hj (Fin.castAdd (0 + 1) i)⟩

private def loadPass2Cfg (_ : Unit) : Store.Prog coreSig (Fin 31 → ℕ) :=
  loadCfgSlice 31 2

private theorem loadPass2Cfg_res (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientResult s (loadPass2Cfg ()) =
      fun i : Fin 31 => (s .cfg).mem (2 + i.val) :=
  (loadCfgSlice_run 31 2 s).1

private theorem loadPass2Cfg_state (s : AddressSpaceStore CorePort) :
    (Store.spec coreSig 0).clientState s (loadPass2Cfg ()) = s :=
  let ⟨_, hs, _, _⟩ := loadCfgSlice_run 31 2 s
  hs

private theorem realizes_loadPass2Cfg :
    Store.Realizes coreSig .exact loadPass2Cfg WordEncoding.encode
      (Function.Embedding.refl (Fin 31 → ℕ)) (fun w _ _ => Fits w 32) (fun _ _ => 0) :=
  realizes_loadCfgSlice 30 2

/-! ## Section 2: `pass2Relocate`, Realization, and `StoreTriple` Specification -/

private abbrev mkPass2Input (c : Fin 31 → ℕ) (a : Pass2Args) : Pass2RelocateInput :=
  { decIn :=
      { lvl0 := a.lvl0, rootU1 := a.rootU1, subRoot := a.subRoot
        depth := c 14, cumBranchBitsDepth := c 15, descBaseOff := c 16, descFieldBits := c 17
        extTabBitOff := c 18, extTabCap := c 19, payloadBaseOff := c 20, leafSlotsBaseOff := c 21
        leafN := c 22, mSp := c 23
        fe := ⟨c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12, c 13⟩ }
    work := ⟨c 24, c 25, c 26, c 27, c 28⟩
    itemsBitOff := c 29, doneOff := c 30, len := a.len, freshValLow := a.freshValLow }

/-- Two-port active Pass-2 low-value relocation: load the `31` static layout words from slots
`2..32` of read-only `CorePort.cfg`, then invoke `pass2RelocateProg` on `CorePort.core` via
`Store.onPort`. -/
def pass2Relocate (a : Pass2Args) : Store.Prog coreSig Unit := do
  let c ← loadPass2Cfg ()
  Store.onPort .core rfl (pass2RelocateProg (mkPass2Input c a))

private def Pass2RelocateStorePreBody (w : ℕ) (a : Pass2Args)
    (s : AddressSpaceStore CorePort) : Prop :=
  let inp := mkPass2Input (fun i : Fin 31 => (s .cfg).mem (2 + i.val)) a
  Fits w 32 ∧ (s .core).width = w ∧ Fits w (s .core).frontier ∧
    Pass2RelocatePre w inp ⟨(s .core).mem, (s .core).frontier⟩ ∧
    ((Memory.spec 0).clientState ⟨(s .core).mem, (s .core).frontier⟩
      (pass2RelocateProg inp)).frontier ≤ (s .core).frontier

/-- Non-exposed safety domain for `pass2Relocate`, discharged by `pass2Relocate_storeTriple`. -/
def Pass2RelocateStorePre (w : ℕ) (a : Pass2Args) (s : AddressSpaceStore CorePort) : Prop :=
  Pass2RelocateStorePreBody w a s

/-- Uniform parameter-free `Store.Realizes coreSig .exact` certificate (`work = 0`) for
`pass2Relocate`. -/
theorem realizes_pass2Relocate :
    Store.Realizes coreSig .exact pass2Relocate WordEncoding.encode WordEncoding.encode
      Pass2RelocateStorePre (fun _ _ => 0) := by
  realize [realizes_loadPass2Cfg, realizesBounded_pass2Relocate]
  all_goals
    obtain ⟨-, hw, hff, hpre, hfr⟩ := h
    simp only [loadPass2Cfg_res, loadPass2Cfg_state]
    first | exact hw | exact hff | exact hpre | exact hfr

private theorem forty_two_le_packOffset {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) :
    42 ≤ packOffset (physPrefixLens h w) 6 := by
  have h6 := packOffset_physPrefixLens h w
  have h0 : physPrefixLens h w ⟨0, by decide⟩ = 36 := rfl
  omega

/-- Bundled canonical preconditions of `pass2Relocate_canonical_spec` at `base = 0` inside
`CorePort.core`, shared by `pass2Relocate_storeTriple` and `exists_pass2Relocate_flat`. -/
structure Pass2CoreReady {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) (a : Pass2Args)
    (oldCode newCode : Fin a.len → ℕ) (s₀ : Memory.State) : Prop where
  /-- Key universe satisfies the weak word-fit bound `U ≤ 2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Value universe satisfies the weak word-fit bound `V ≤ 2 ^ w`. -/
  v_le : V ≤ 2 ^ w
  /-- Core memory state is `w`-bit well-formed. -/
  wf : Memory.WellFormed w s₀
  /-- Core frontier covers the canonical dictionary block `[0, totalSpaceWords h w)`. -/
  frontier_ge : totalSpaceWords h w ≤ s₀.frontier
  /-- Canonical `LevelDesc` table is loaded in `s₀.mem`. -/
  desc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h w 0).mm.streamBase (canonicalTreeLayout h w 0).dfs.descBaseOff
    (canonicalTreeLayout h w 0).dfs.descFieldBits w (canonicalSchedule h).cap s₀.mem
  /-- Subtree root level is at least `1`. -/
  lvl0_pos : 1 ≤ a.lvl0
  /-- Subtree root level is at most `depth`. -/
  lvl0_le : a.lvl0 ≤ (canonicalSchedule h).depth
  /-- Owning level-1 root index is in range. -/
  rootU1_lt : a.rootU1 < (canonicalSchedule h).numNodes 1
  /-- Subtree root node index is in range at level `a.lvl0`. -/
  subRoot_lt : a.subRoot < (canonicalSchedule h).numNodes a.lvl0
  /-- Item count fits in `workMaxSubtreeItems`. -/
  len_le_max : a.len ≤ workMaxSubtreeItems (canonicalSchedule h)
  /-- Item count fits in `2 ^ (idBits a.lvl0 / 4)`. -/
  len_le_qb : a.len ≤ 2 ^ ((canonicalSchedule h).idBits a.lvl0 / 4)
  /-- Fresh-insert payload fits in `valLowBitsOf h` bits. -/
  fresh_lt : a.freshValLow < 2 ^ valLowBitsOf h
  /-- Item-buffer field `f4` stores `oldCode`. -/
  old_eq : ∀ k : Fin a.len, (readItemTuple (canonicalItemBuf h w 0) s₀.mem k.val).f4 = oldCode k
  /-- Item-buffer field `f1` stores `newCode`. -/
  new_eq : ∀ k : Fin a.len, (readItemTuple (canonicalItemBuf h w 0) s₀.mem k.val).f1 = newCode k
  /-- Source slot codes are pairwise distinct. -/
  old_inj : Function.Injective oldCode
  /-- Target slot codes are pairwise distinct. -/
  new_inj : Function.Injective newCode
  /-- Shared level-1 root value pool, external strict-ancestor slot table, and active slot-code
  bounds witnessed by `(count1, extLen, counts, vals)`. -/
  pool_codes : ∃ (count1 extLen : ℕ) (counts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
    RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) counts vals s₀.mem ∧
    count1 ≤ counts a.rootU1 ∧
    ExtTabValid (canonicalSchedule h)
      (mkCanonicalSlotDecodeCfg h w 0 a.lvl0 a.rootU1 a.subRoot) a.lvl0 count1 extLen s₀.mem ∧
    (∀ k : Fin a.len, oldCode k = 0 ∨
      CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits a.lvl0 / 4)
        a.lvl0 count1 extLen (oldCode k)) ∧
    (∀ k : Fin a.len,
      CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits a.lvl0 / 4)
        a.lvl0 count1 extLen (newCode k))

/-- Canonical safety precondition and framed `Store.StoreTriple`
(`cost ≤ 79 + 80 * 2 ^ qB + 886 * len`) for `pass2Relocate`, preserving `CorePort.cfg` and every
word in the appended radix-scratch suffix `[totalSpaceWords h w, (s .core).frontier)`. -/
theorem pass2Relocate_storeTriple {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {a : Pass2Args} {oldCode newCode : Fin a.len → ℕ} {s : AddressSpaceStore CorePort}
    (hcfg : CfgRep h w (s .cfg)) (hw : (s .core).width = w)
    (hrdy : Pass2CoreReady h w a oldCode newCode ⟨(s .core).mem, (s .core).frontier⟩) :
    Pass2RelocateStorePre w a s ∧
      Store.StoreTriple w s (pass2Relocate a)
        (79 + 80 * 2 ^ ((canonicalSchedule h).idBits a.lvl0 / 4) + 886 * a.len)
        (StoreFootprint.only {.core}) fun _ s' =>
          s' .cfg = s .cfg ∧
          (∀ idx, totalSpaceWords h w ≤ idx → idx < (s .core).frontier →
            (s' .core).mem idx = (s .core).mem idx) ∧
          Pass2RelocatePost h w 0 a.lvl0 a.rootU1 a.subRoot a.len a.freshValLow
            oldCode newCode ⟨(s .core).mem, (s .core).frontier⟩
            ⟨(s' .core).mem, (s' .core).frontier⟩ := by
  obtain ⟨hU, hV, hwf, hfr, hdesc, h1, hℓ₀, hru, hu₀, hlen, hlen_qb, hfresh, hold_eq, hnew_eq,
    hold_inj, hnew_inj, ⟨_, _, _, _, hpool, hcnt1, hext, hold_code, hnew_code⟩⟩ := hrdy
  obtain ⟨hpre, hft⟩ := pass2Relocate_canonical_spec (base := 0) h hU hV hwf
    ((Nat.zero_add _).le.trans hfr) hdesc hpool h1 hℓ₀ hru hu₀ hcnt1 hext hlen hlen_qb hfresh
    hold_eq hnew_eq hold_inj hnew_inj hold_code hnew_code
  have hceq : (fun i : Fin 31 => (s .cfg).mem (2 + i.val)) =
      fun i : Fin 31 => canonicalCfgWord h w (2 + i.val) :=
    funext fun i => hcfg.2 (2 + i.val) (show 2 + i.val < 36 by omega)
  have hinp : mkPass2Input (fun i : Fin 31 => (s .cfg).mem (2 + i.val)) a =
      Pass2RelocateInput.ofLayout (canonicalTreeLayout h w 0)
        a.lvl0 a.rootU1 a.subRoot a.len a.freshValLow := by
    rw [hceq]
    rfl
  have hfs := (fits_fullSpaceWords (w := w) h hU hV).2
  have h42 : 42 ≤ fullSpaceWords h w := (forty_two_le_packOffset h w).trans (Nat.le_add_right _ _)
  obtain ⟨-, -, -, hpost₀⟩ := Memory.framedTriple_iff.mp hft
  have hfr0 : ((Memory.spec 0).clientState ⟨(s .core).mem, (s .core).frontier⟩
      (pass2RelocateProg (Pass2RelocateInput.ofLayout (canonicalTreeLayout h w 0)
        a.lvl0 a.rootU1 a.subRoot a.len a.freshValLow))).frontier ≤ (s .core).frontier := by
    rw [← Cslib.WordRAM.Realization.clientState_width w]
    exact hpost₀.frontier_eq.le
  refine ⟨⟨by fits, hw, hwf.frontier_fits, by rwa [← hinp] at hpre, by rwa [← hinp] at hfr0⟩, ?_⟩
  have hld := loadCfgSlice_triple (w := w) 31 2 s
    ((by decide : 2 + 31 ≤ cfgWords).trans hcfg.1)
    (fun i hi => (hcfg.2 (2 + i) (show 2 + i < 36 by omega)).le.trans_lt
      (canonicalCfgWord_fits h hU hV (2 + i)))
  have hof := Store.StoreTriple.of_framedTriple (σ := coreSig) CorePort.core rfl hw
    (fun idx _ => hwf.mem_fits idx) hft (fun _ _ hp => hp.frontier_eq.le)
  rw [← hinp] at hof
  obtain ⟨hv, hcost, hms, hoth, hmod, hpost⟩ := Store.storeTriple_iff.mp hof
  have hst_eq := (canonical_streamBase_add_eq (w := w) (base := 0) h).trans (Nat.zero_add _)
  let q : (Fin 31 → ℕ) → Store.Prog coreSig Unit :=
    fun c => Store.onPort (σ := coreSig) CorePort.core rfl (pass2RelocateProg (mkPass2Input c a))
  rw [show pass2Relocate a = loadCfgSlice 31 2 >>= q from rfl]
  refine Store.StoreTriple.bind (σ := coreSig) (F := StoreFootprint.only {CorePort.core})
    (F₂ := StoreFootprint.only {CorePort.core}) (q := q) hld ?_
    (fun _ _ hm => by simp only [StoreFootprint.only, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false] at hm)
    Set.Subset.rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
    (show 31 + (48 + 80 * 2 ^ ((canonicalSchedule h).idBits a.lvl0 / 4) + 886 * a.len) ≤
      79 + 80 * 2 ^ ((canonicalSchedule h).idBits a.lvl0 / 4) + 886 * a.len by omega)
  rintro c s' ⟨hc, hs'⟩
  subst hc hs'
  exact Store.storeTriple_iff.mpr ⟨hv, hcost, hms, hoth .cfg (by decide),
    fun idx hlo hhi => hmod.mem_eq_of_not_mem hhi (fun hm =>
      Nat.not_lt_of_ge hlo (hm.2.trans_eq hst_eq)), hpost⟩

attribute [local irreducible] pass2Relocate

/-! ## Section 3: End-to-End Flat Word-RAM Compilation -/

private def loadCfgWidthCode {r' : ℕ} (rBase rW : Fin r') : Cslib.WordRAM.Code .exact r' :=
  .seq (.op (.const rW 8))
    (.seq (.op (addOp exactAdditiveSimExact rW rBase rW)) (.op (.load rW rW)))

private theorem loadCfgWidth_exec {r' w base L : ℕ} {rBase rW : Fin r'}
    {x₀ : Cslib.WordRAM.Data r'} (hne : rBase ≠ rW) (hfitL : Fits w L)
    (h8L : base + 8 < L) (hb0 : x₀.regs rBase = base) (h8 : x₀.mem (base + 8) = w) :
    ExecBounded w L (loadCfgWidthCode rBase rW) x₀ (x₀.set rW w) 3 := by
  have hsum : (x₀.set rW 8).regs rBase + (x₀.set rW 8).regs rW = base + 8 := by
    rw [Cslib.WordRAM.Data.set_regs, Function.update_of_ne hne, Function.update_self, hb0]
  have hadd : ExecBounded w L (.op (addOp exactAdditiveSimExact rW rBase rW))
      (x₀.set rW 8) (x₀.set rW (base + 8)) 1 := ExecBounded.op trivial (by
    rw [eval_addOp _ _ _ _ _ (Eq.mpr (congrArg (Fits w) hsum) (by fits)), hsum,
      Cslib.WordRAM.Data.set_set])
  have hx₂r : (x₀.set rW (base + 8)).regs rW = base + 8 := Function.update_self _ _ _
  have hld := ExecBounded.load (B := .exact) (w := w) (L := L)
    (d := rW) (a := rW) (x := x₀.set rW (base + 8)) (by omega)
  rw [hx₂r, Cslib.WordRAM.Data.set_mem, h8, Cslib.WordRAM.Data.set_set] at hld
  exact (ExecBounded.const (B := .exact) (L := L) (d := rW) (x := x₀)
    (show Fits w 8 by fits)).seq (hadd.seq hld)

/-- Uniform parameter-free flat `Cslib.WordRAM.Code .exact` emitter for `pass2Relocate` over the
seven-port packed layout at any runtime base `base`. Prepends three flat instructions loading `w`
from `cfg` slot `2` (`base + 8`) into `rg.rW` (so callers need not pre-load `w`), runs in at most
`29 + 3 * (C * (80 + 80 * 2 ^ qB + 886 * a.len))` steps, and preserves `¬ReadsWidth`, `[0, base)`,
the `6`-word header, `Finset.range L`, `cfg`, all five bridge ports, the appended radix-scratch
suffix, and every flat register outside `Set.range (rg.rm ∘ rg.pack.slot)` other than `rg.rW`. -/
theorem exists_pass2Relocate_flat :
    ∃ (nScr C : ℕ)
      (emit : ∀ {r_p r' : ℕ}, CoreFlatRegs (5 + (nScr + 1)) r_p r' →
        Cslib.WordRAM.Code .exact r'),
      ∀ {r_p r' : ℕ} (rg : CoreFlatRegs (5 + (nScr + 1)) r_p r'),
        ¬(emit rg).ReadsWidth ∧
        (rg.rW ≠ rg.rLen →
        ∀ {U V n R p_min q_min p_max q_max w base L : ℕ}
          (h : ValidRegime U V n R p_min q_min p_max q_max)
          (a : Pass2Args) (oldCode newCode : Fin a.len → ℕ)
          (x₀ : Cslib.WordRAM.Data r'),
          let st₀ := decodePhysStore h w base L x₀.mem
          x₀.Bounded w →
          x₀.regs (rg.rm rg.rBase0) = base →
          x₀.regs rg.rLen = L →
          (∀ i : Fin 5, x₀.regs (rg.rm (rg.pack.regMap (Fin.castAdd (nScr + 1) i))) =
            encPass2Args a i) →
          HasPackHeaderAt base (physPrefixLens h w)
            (Cslib.WordRAM.AddressSpace.ofMem w L x₀.mem) →
          CfgRep h w (st₀ .cfg) →
          Pass2CoreReady h w a oldCode newCode ⟨(st₀ .core).mem, (st₀ .core).frontier⟩ →
          ∃ z : Cslib.WordRAM.Data r',
            let st' := decodePhysStore h w base L z.mem
            ExecBounded w L (emit rg) x₀ z
              (29 + 3 * (C * (80 + 80 * 2 ^ ((canonicalSchedule h).idBits a.lvl0 / 4) +
                886 * a.len))) ∧
            z.Bounded w ∧
            Cslib.WordRAM.Modifies (Finset.range L) x₀.mem z.mem ∧
            (∀ addr < base, z.mem addr = x₀.mem addr) ∧
            HasPackHeaderAt base (physPrefixLens h w)
              (Cslib.WordRAM.AddressSpace.ofMem w L z.mem) ∧
            (∀ p : PhysPort, p ≠ .core → st' p = st₀ p) ∧
            (∀ idx, totalSpaceWords h w ≤ idx → idx < (st₀ .core).frontier →
              (st' .core).mem idx = (st₀ .core).mem idx) ∧
            Pass2RelocatePost h w 0 a.lvl0 a.rootU1 a.subRoot a.len a.freshValLow
              oldCode newCode ⟨(st₀ .core).mem, (st₀ .core).frontier⟩
              ⟨(st' .core).mem, (st' .core).frontier⟩ ∧
            (∀ j : Fin r', j ∉ Set.range (rg.rm ∘ rg.pack.slot) → j ≠ rg.rW →
              z.regs j = x₀.regs j)) := by
  obtain ⟨nScr, C, emitCore, hspec⟩ := realizes_pass2Relocate
  let src : Fin 5 → Fin (5 + (nScr + 1)) := Fin.castAdd (nScr + 1)
  let tmp : Fin (0 + nScr + 1) → Fin (5 + (nScr + 1)) := fun j => ⟨5 + j.val, by omega⟩
  obtain ⟨hnw, hrun⟩ := hspec src tmp
    (fun i j he => Fin.ext (Nat.add_left_cancel
      (show 5 + i.val = 5 + j.val from congrArg Fin.val he)))
    (fun i j he => by
      have hi : i.val < 5 := i.isLt
      have hv : i.val = 5 + j.val := congrArg Fin.val he
      omega)
  refine ⟨nScr, C, fun rg =>
    .seq (loadCfgWidthCode (rg.rm rg.rBase0) rg.rW)
      (compileCoreToFlat exactAdditiveSimExact rg (emitCore src tmp)),
    fun rg => ⟨fun hr => hr.elim
      (fun h1 => h1.elim id fun h2 => h2.elim (addOp_not_readsWidth _ _ _ _) id)
      (compileCoreToFlat_not_readsWidth _ _ hnw),
      fun hrW_ne {_ _ _ _ _ _ _ _ w base L} h a oldCode newCode x₀
        hx₀ hb0 hLen hin hhdr hcfg hrdy => ?_⟩⟩
  let st₀ := decodePhysStore h w base L x₀.mem
  have h42 : base + 42 ≤ L := (Nat.add_le_add_left (forty_two_le_packOffset h w) base).trans hhdr.1
  have h8 : x₀.mem (base + 8) = w := by
    have hs : (if 2 < 36 ∧ base + 6 + 2 < L then
        (if base + 6 + 2 < L then x₀.mem (base + 6 + 2) else 0) else 0) = w :=
      hcfg.2 2 (by decide)
    rw [ite_eq_left ⟨by decide, by omega⟩, ite_eq_left (by omega)] at hs
    exact hs
  have hpre3 := loadCfgWidth_exec (fun he => rg.rW_notMem ⟨_, he⟩)
    (hLen.symm.le.trans_lt (hx₀.1 rg.rLen)) (by omega) hb0 h8
  let x₃ := x₀.set rg.rW w
  have hx₃_bd := hpre3.bounded hx₀
  have hx₃_reg {j} (hj : j ≠ rg.rW) : x₃.regs j = x₀.regs j := Function.update_of_ne hj _ _
  have hx₃_rm (i : Fin _) : x₃.regs (rg.rm i) = x₀.regs (rg.rm i) :=
    hx₃_reg fun he => rg.rW_notMem ⟨i, he⟩
  let x_c : Cslib.WordRAM.AddressSpace.Data CorePort (5 + (nScr + 1)) :=
    ⟨x₃.regs ∘ rg.rm ∘ rg.pack.regMap, fun | .cfg => st₀ .cfg | .core => st₀ .core⟩
  have hhost_bd := ofMem_bounded (fr := L) fun a _ => hx₀.2 a
  obtain ⟨hpre, htr⟩ := pass2Relocate_storeTriple (s := x_c.addressSpaces) h hcfg rfl hrdy
  obtain ⟨hv, hcost, -, -, hscr, hpost⟩ := Store.storeTriple_iff.mp htr
  obtain ⟨y, hy, hys, -, -⟩ := hrun w a x_c
    ⟨fun _ => hx₃_bd.1 _, fun | .cfg => hhost_bd.slice _ _ | .core => hhost_bd.slice _ _⟩
    (funext fun i => (hx₃_rm _).trans (hin i)) hpre hv
  obtain ⟨_, _, z, ⟨hy_c, -⟩, hex, hz_bd, hmod, hbelow, hhdr', hcore, hkeep, -, hrout⟩ :=
    compileCoreToFlat_execBounded h exactAdditiveSimExact rg hx₃_bd
      ((hx₃_rm _).trans hb0) ((hx₃_reg hrW_ne.symm).trans hLen) (Function.update_self _ _ _)
      hhdr hy
  rw [hy_c, hys] at hcore
  rw [← hcore] at hscr hpost
  have hC : C * (Store.cost (pass2Relocate a) x_c.addressSpaces + 0 + 1) ≤
      C * (80 + 80 * 2 ^ ((canonicalSchedule h).idBits a.lvl0 / 4) + 886 * a.len) :=
    Nat.mul_le_mul_left C (by omega)
  exact ⟨z, (hpre3.seq hex).mono
      ((Nat.add_assoc 3 26 _).symm.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hC) 29)),
    hz_bd, hmod, hbelow, hhdr', hkeep, hscr, hpost,
    fun j hj hjw => (hrout j hj).trans (hx₃_reg hjw)⟩

/-! ## Section 4: Closed Non-Vacuity Witness at `U = V = 2 ^ w` and `base = 2` -/

private def exCoreFlatRegs (r_c : ℕ) : CoreFlatRegs r_c (r_c + 2 * 6 + 2 + 1)
    (r_c + 2 * 6 + 2 + 1 + 2) where
  pack := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  rBase0 := Fin.last _
  rBase0_notMem := fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi
  rm := Fin.castAdd 2
  rm_inj := Fin.castAdd_injective _ 2
  rLen := ⟨r_c + 2 * 6 + 2 + 1, by omega⟩
  rLen_notMem := fun ⟨i, hi⟩ => by
    have hv : i.val = r_c + 2 * 6 + 2 + 1 := congrArg Fin.val hi
    omega
  rW := ⟨r_c + 2 * 6 + 2 + 1 + 1, by omega⟩
  rW_notMem := fun ⟨i, hi⟩ => by
    have hv : i.val = r_c + 2 * 6 + 2 + 1 + 1 := congrArg Fin.val hi
    omega

private theorem ex_core_ready :
    ∃ (k : ℕ) (h : ValidRegime (2 ^ (2 * k)) (2 ^ (2 * k)) (2 ^ k) (2 ^ k) 1 1 1 1)
      (cm : ℕ → ℕ),
      let w := 2 * k
      Fits w (2 + fullSpaceWords h w) ∧ (∀ a, Fits w (cm a)) ∧
      (∀ a, coreWords h w ≤ a → cm a = 0) ∧
      Pass2CoreReady h w ⟨2, 0, 0, 0, 0⟩ Fin.elim0 Fin.elim0 ⟨cm, coreWords h w⟩ := by
  obtain ⟨k, h, s₀, -, -, -, hwf₀, hdesc₀, -⟩ := exists_canonical_desc_witness
  let w := 2 * k
  let P := canonicalSchedule h
  obtain ⟨h5, hfs_fit⟩ := fits_fullSpaceWords (w := w) h le_rfl le_rfl
  have h8 := validRegime_eight_mul_n_mul_w_lt_two_pow (w := w) h le_rfl
  have h42 : 42 ≤ fullSpaceWords h w := (forty_two_le_packOffset h w).trans (Nat.le_add_right _ _)
  have hfitL : Fits w (2 + fullSpaceWords h w) := by
    have h5a := Nat.mul_assoc 5 (2 ^ k) w
    have h8a := Nat.mul_assoc 8 (2 ^ k) w
    change 2 + fullSpaceWords h w < 2 ^ w
    omega
  have hcw_fit : Fits w (coreWords h w) :=
    (physPrefixLens_le_fullSpaceWords h w ⟨1, by decide⟩).trans_lt hfs_fit
  let s₀' : Memory.State :=
    ⟨(Cslib.WordRAM.AddressSpace.ofMem w (coreWords h w) s₀.mem).mem, coreWords h w⟩
  have hsp_le : totalSpaceWords h w ≤ coreWords h w := by
    dsimp only [coreWords]
    omega
  have hrf := canonical_rootForestEnvValid (base := 0) (s := s₀') h le_rfl le_rfl
    ((Nat.zero_add _).le.trans hsp_le)
  have hwf₀' : Memory.WellFormed w s₀' :=
    ⟨hcw_fit, (ofMem_bounded (fr := coreWords h w) fun a _ => hwf₀.mem_fits a).mem_fits⟩
  obtain ⟨-, -, -, ⟨hfr_s, hwf_s, hpool, -, hinit_eq⟩, hz_s⟩ := Memory.framedTriple_iff.mp
    (Memory.FramedTriple.zeroAbove (fun _ ha => ite_eq_right (Nat.not_lt_of_ge ha))
      (poolInitDir_framedTriple hrf.pool hwf₀' hrf.frontier_le))
  have ctx := canonical_preForest_ctx (w := w) h le_rfl
  have hdesc := hdesc₀.congr fun o _ hh =>
    (hinit_eq o _ (Or.inl ((hh.trans ctx.desc_le_fbo).trans
      (coreStreamCut_mono h (by decide : 23 ≤ 24))))).trans
      (readBitsAt_congr_of_add_le ctx.w_pos
        ((hh.trans ctx.desc_le_fbo).trans (forestBitOff_lt_layoutTotalBits h).le)
        fun _ _ ha => ite_eq_left (ha.trans_le hrf.frontier_le))
  exact ⟨k, h, _, hfitL, hwf_s.mem_fits, fun _ ha => hz_s _ (hfr_s.le.trans ha),
    ⟨le_rfl, le_rfl, ⟨hcw_fit, hwf_s.mem_fits⟩, hsp_le, hdesc, by decide, P.two_le_depth,
      P.numNodes_pos 1, P.numNodes_pos 2, Nat.zero_le _, Nat.zero_le _, Nat.two_pow_pos _,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      ⟨0, 0, fun _ => 0, fun _ _ => 0, hpool, le_rfl,
        ⟨Nat.zero_le _, fun _ _ => by omega, fun _ _ => by omega⟩,
        fun i => i.elim0, fun i => i.elim0⟩⟩⟩

/-- Closed, unconditional witness at `U = V = 2 ^ w` and `base = 2` (`len = 0`, `rW` initialized to
`0`) exercising `exists_pass2Relocate_flat`, `exists_pack_decodePhysStore`, `fullSpaceWords_le`,
and `coreRadixBases_valid`. -/
private example :
    ∃ (w n r' T : ℕ) (h : ValidRegime (2 ^ w) (2 ^ w) n n 1 1 1 1)
      (flat : Cslib.WordRAM.Code .exact r') (x₀ z : Cslib.WordRAM.Data r'),
      let L := 2 + fullSpaceWords h w
      let st₀ := decodePhysStore h w 2 L x₀.mem
      let st' := decodePhysStore h w 2 L z.mem
      fullSpaceWords h w ≤
        (infoBits (2 ^ w) (2 ^ w) n + (layoutSpaceConst + 28) * n + w - 1) / w + 74 ∧
      RadixScratchValid h w 0 1 (workMaxSubtreeItems (canonicalSchedule h))
        (coreWords h w) (coreRadixBases h w) ∧
      ¬flat.ReadsWidth ∧ ExecBounded w L flat x₀ z T ∧ z.Bounded w ∧
      Cslib.WordRAM.Modifies (Finset.range L) x₀.mem z.mem ∧
      z.mem 0 = 1 ∧ z.mem 1 = 1 ∧ z.mem L = 1 ∧
      (st' .cfg).mem 0 = 2 ^ w - 1 ∧ (st' .cfg).mem 1 = 2 ^ w - 1 ∧
      (∀ p : PhysPort, p ≠ .core → st' p = st₀ p) ∧
      (∀ p : PhysPort, p ≠ .cfg → p ≠ .core → (st' p).mem 0 = 1) ∧
      Pass2RelocatePost h w 0 2 0 0 0 0 Fin.elim0 Fin.elim0
        ⟨(st₀ .core).mem, (st₀ .core).frontier⟩ ⟨(st' .core).mem, (st' .core).frontier⟩ := by
  obtain ⟨nScr, _, emit, hflat⟩ := exists_pass2Relocate_flat
  obtain ⟨k, h, cm, hfitL, hcm, hcz, hrdy⟩ := ex_core_ready
  let w := 2 * k
  let L := 2 + fullSpaceWords h w
  let r_c := 5 + (nScr + 1)
  let r_p := r_c + 2 * 6 + 2 + 1
  let rg := exCoreFlatRegs r_c
  have ⟨hfit2, hfit1⟩ : Fits (2 * k) 2 ∧ Fits (2 * k) 1 := ⟨by fits, by fits⟩
  let st : AddressSpaceStore PhysPort := fun
    | .cfg => .ofMem w cfgWords (canonicalCfgWord h w) | .core => ⟨w, coreWords h w, cm⟩
    | p => .ofMem w (physPortWords h w p) (fun _ => 1)
  obtain ⟨mem, hmem_lt, hmem_pre, hmem_ge, hhdr, hdec⟩ :=
    exists_pack_decodePhysStore h (fun _ : Fin 2 => 1) (fun _ => 1) st (fun _ => hfit1)
      (fun i => (physPrefixLens_le_fullSpaceWords h w i).trans_lt
        (fits_fullSpaceWords (w := w) h le_rfl le_rfl).2)
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) (fun
        | .cfg => ofMem_bounded fun a _ => canonicalCfgWord_fits (w := w) h le_rfl le_rfl a
        | .core => ⟨fun a _ => hcm a, hcz⟩
        | .rootPref | .bridgeSeed | .overflowCnt | .overflowSlots | .rKeys =>
          ofMem_bounded fun _ _ => hfit1)
  have hmem_bd (a : ℕ) : Fits w (mem a) := if ha : a < L then hmem_lt a ha
    else Eq.mpr (congrArg (Fits w) (hmem_ge a (Nat.le_of_not_lt ha))) hfit1
  have hcfg : CfgRep h w (decodePhysStore h w 2 L mem .cfg) :=
    Eq.mpr (congrArg (CfgRep h w) (congrFun hdec .cfg)) ⟨le_rfl, fun _ hi => ite_eq_left hi⟩
  let initRegs (j : Fin (r_p + 2)) : ℕ :=
    if h5 : j.val < 5 then encPass2Args ⟨2, 0, 0, 0, 0⟩ ⟨j.val, h5⟩
    else if j.val = r_c + 2 * 6 + 2 then 2 else if j.val = r_p then L else 0
  have hreg_bd (j : Fin (r_p + 2)) : Fits w (initRegs j) := by
    dsimp only [initRegs]
    split_ifs with h5
    · exact encPass2Args_fits hfit2 (fits_zero w) (fits_zero w) (fits_zero w) (fits_zero w)
        ⟨j.val, h5⟩
    · exact hfit2
    · exact hfitL
    · exact fits_zero w
  obtain ⟨hnw, hrun⟩ := hflat rg
  obtain ⟨z, hex, hz_bd, hmod, hbelow, -, hkeep, -, hpost, -⟩ :=
    hrun (fun he => Nat.succ_ne_self r_p (show r_p + 1 = r_p from congrArg Fin.val he))
      h ⟨2, 0, 0, 0, 0⟩ Fin.elim0 Fin.elim0 ⟨initRegs, mem⟩ ⟨hreg_bd, hmem_bd⟩
      (by
        dsimp only [initRegs, rg, exCoreFlatRegs, Fin.val_castAdd, Fin.val_last]
        rw [dite_eq_right (by omega), ite_eq_left rfl])
      (by
        dsimp only [initRegs, rg, exCoreFlatRegs]
        rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl])
      (fun i => dite_eq_left i.isLt) hhdr hcfg
      (Eq.mpr (congrArg (fun b : Cslib.WordRAM.AddressSpace => Pass2CoreReady h w
        ⟨2, 0, 0, 0, 0⟩ Fin.elim0 Fin.elim0 ⟨b.mem, b.frontier⟩) (congrFun hdec .core)) hrdy)
  have hcfg' := hkeep .cfg (by decide)
  exact ⟨w, 2 ^ k, r_p + 2, _, h, emit rg, ⟨initRegs, mem⟩, z, fullSpaceWords_le h,
    coreRadixBases_valid h le_rfl (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      le_rfl le_rfl, hnw, hex, hz_bd, hmod,
    (hbelow 0 (by decide)).trans (hmem_pre 0), (hbelow 1 (by decide)).trans (hmem_pre 1),
    (hmod L Finset.notMem_range_self).trans (hmem_ge L le_rfl),
    (congrArg (fun b => b.mem 0) hcfg').trans (hcfg.2 0 (by decide)),
    (congrArg (fun b => b.mem 1) hcfg').trans (hcfg.2 1 (by decide)),
    hkeep, fun p h1 h2 => (congrArg (fun b => b.mem 0) ((hkeep p h2).trans (congrFun hdec p))).trans
      (by cases p <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl), hpost⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
