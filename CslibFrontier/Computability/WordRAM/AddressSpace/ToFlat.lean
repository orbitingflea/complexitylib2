/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.Computability.WordRAM.BoundedExec

/-!
# Zero-overhead lowering of single-port fixed address-space code to flat Word RAM

This module lowers a structured single-port non-resizable address-space program
`c : Code σ B r` (`σ : AddressSpaceSig Unit`, `σ () ≤ .readWrite .fixed`) into a flat
`Cslib.WordRAM.Code B r'` via `Cslib.Program.Code.map` along an injective register embedding
`rm : Fin r → Fin r'`. Data instructions and random draws are renamed directly, `Op.grow` and
`Op.shrink` are ruled out by `σ () ≤ .readWrite .fixed`, and `Op.addressSpaceLen` and
`Op.addressSpaceWidth` lower to single-step register copies from caller-supplied registers `rLen`
and `rW` outside `Set.range rm` (which need not be distinct when at most one is read or when both
hold the same value).

Because `Op.addressSpaceLen` and `Op.addressSpaceWidth` become register copies, `Code.toFlat` is
computable, preserves assembled size and `ReadsWidth` exactly, and executes with `1×` step count
under `Cslib.WordRAM.ExecBounded w L` while modifying memory only inside `Finset.range L`
(`Cslib.WordRAM.Modifies`). The value hypotheses on `rLen` and `rW` are gated on both syntactic
occurrence in `c.ops` and `Fits w`, so width-blind callers whose code contains no
`Op.addressSpaceWidth` never need to load the CPU word width `w` into `rW`. Note that
`AddressSpaceAdapter.fixedSlice`'s untaken out-of-bounds branch emits `Op.addressSpaceLen`, so
`packWithHeaderAt` callers touching a prefix bank trigger `hLen` and must preload
`x₀.regs rLen = L` whenever `Fits w L`. Flat `Data.Bounded w` on the lowered exit state follows from
`ExecBounded.bounded` whenever `x₀.Bounded w`.

This module is original library infrastructure and adds no direct imports from
`CslibFrontier.DataStructure` (though `BoundedExec` transitively imports
`CslibFrontier.DataStructure.StateTransition` modules).

## Main definitions

* `Cslib.WordRAM.AddressSpace.Code.toFlat`, `Cslib.WordRAM.AddressSpace.Code.size_toFlat`:
  computable `1×` lowering of single-port fixed `Code` to flat `WordRAM.Code` (with `@[simp]` size
  preservation).
* `Cslib.WordRAM.AddressSpace.embedFlat`, `Cslib.WordRAM.AddressSpace.embedFlat_regs_apply`,
  `Cslib.WordRAM.AddressSpace.embedFlat_regs_of_notMem`: semantic state splice onto a flat host
  state (noncomputable via `WordRAM.Data.extend`), with register-lookup interface lemmas.

## Main results

* `Cslib.WordRAM.AddressSpace.Code.readsWidth_toFlat`: `Code.toFlat` preserves `ReadsWidth` (and
  hence `¬ReadsWidth`) exactly.
* `Cslib.WordRAM.AddressSpace.Code.toFlat_execBounded`: `1×` deterministic lowering from
  `CodeExecPeak` to `ExecBounded w L` plus `Modifies (Finset.range L)`.
-/

public section

namespace Cslib.WordRAM.AddressSpace

variable {σ : AddressSpaceSig Unit} {B : Basis} {r r' : ℕ}

/-! ## Syntactic lowering -/

private def opToFlat (hfix : σ () ≤ .readWrite .fixed)
    (rm : Fin r → Fin r') (rLen rW : Fin r') : Op σ B r → WordRAM.Op B r'
  | .const d v => .const (rm d) v
  | .copy d s => .copy (rm d) (rm s)
  | .alu f d args => .alu f (rm d) (rm ∘ args)
  | .load d _ a => .load (rm d) (rm a)
  | .store _ _ a s => .store (rm a) (rm s)
  | .grow _ () ht =>
    let ⟨_, hgrow, _⟩ := hfix
    nomatch hgrow ht
  | .shrink () ht =>
    let ⟨_, _, hshrink⟩ := hfix
    nomatch hshrink ht
  | .addressSpaceLen d _ => .copy (rm d) rLen
  | .addressSpaceWidth d _ => .copy (rm d) rW

private def atomToFlat (hfix : σ () ≤ .readWrite .fixed)
    (rm : Fin r → Fin r') (rLen rW : Fin r') : Atom σ B r → WordRAM.GenericOp B r'
  | .op o => .inl (opToFlat hfix rm rLen rW o)
  | .rand dst src => .inr (rm dst, rm src)

/-- Lower a single-port non-resizable structured address-space program to flat `WordRAM.Code` along
`rm`, replacing `Op.addressSpaceLen` and `Op.addressSpaceWidth` with copies from `rLen` and `rW`. -/
def Code.toFlat (hfix : σ () ≤ .readWrite .fixed)
    (rm : Fin r → Fin r') (rLen rW : Fin r') (c : Code σ B r) : WordRAM.Code B r' :=
  c.map (atomToFlat hfix rm rLen rW) (Cond.rename rm)

/-- `Code.toFlat` preserves the exact assembled instruction count. -/
@[simp] theorem Code.size_toFlat (hfix : σ () ≤ .readWrite .fixed)
    (rm : Fin r → Fin r') (rLen rW : Fin r') (c : Code σ B r) :
    (c.toFlat hfix rm rLen rW).size = c.size :=
  Cslib.Program.Code.size_map _ _ _

/-- `Code.toFlat` reads the CPU register width `w` if and only if the source program does. -/
@[simp] theorem Code.readsWidth_toFlat (hfix : σ () ≤ .readWrite .fixed)
    (rm : Fin r → Fin r') (rLen rW : Fin r') (c : Code σ B r) :
    (c.toFlat hfix rm rLen rW).ReadsWidth ↔ c.ReadsWidth := by
  induction c with
  | skip => exact ⟨False.elim, Code.readsWidth_skip⟩
  | op a =>
    cases a with
    | rand d s => exact ⟨False.elim, Code.readsWidth_rand d s⟩
    | op o =>
      refine Iff.trans ?_ (Code.readsWidth_op o).symm
      cases o with
      | const | copy | alu | load | store | addressSpaceLen | addressSpaceWidth => exact Iff.rfl
      | grow _ t ht =>
        cases t
        obtain ⟨_, hgrow, _⟩ := hfix
        exact nomatch hgrow ht
      | shrink t ht =>
        cases t
        obtain ⟨_, _, hshrink⟩ := hfix
        exact nomatch hshrink ht
  | seq c₁ c₂ ih₁ ih₂ => exact (or_congr ih₁ ih₂).trans (Code.readsWidth_seq c₁ c₂).symm
  | branch cd pos neg ihp ihn =>
    exact (or_congr ihp ihn).trans (Code.readsWidth_branch cd pos neg).symm
  | loop _ _ ih | loopUntil _ _ ih => exact ih

/-! ## Flat state embedding -/

/-- Splice a single-port address-space state `x` into a flat host state `x₀`, writing `x.regs` back
along `rm` via `WordRAM.Data.extend` and overlaying `(x.addressSpaces ()).mem` on `[0, L)`. Used
only to state lowering semantics; `Code.toFlat` itself is computable. -/
@[expose] noncomputable def embedFlat (rm : Fin r → Fin r') (L : ℕ)
    (x₀ : WordRAM.Data r') (x : Data Unit r) : WordRAM.Data r' :=
  WordRAM.Data.extend rm
    ⟨x.regs, fun a => if a < L then (x.addressSpaces ()).mem a else x₀.mem a⟩ x₀

/-- Reading a mapped register `rm i` of `embedFlat` returns `x.regs i` when `rm` is injective. -/
theorem embedFlat_regs_apply {rm : Fin r → Fin r'} (hrm : rm.Injective) {L : ℕ}
    {x₀ : WordRAM.Data r'} {x : Data Unit r} (i : Fin r) :
    (embedFlat rm L x₀ x).regs (rm i) = x.regs i :=
  hrm.extend_apply _ _ i

/-- Registers outside `Set.range rm` retain their values from `x₀` in `embedFlat`. -/
theorem embedFlat_regs_of_notMem {rm : Fin r → Fin r'} {L : ℕ}
    {x₀ : WordRAM.Data r'} {x : Data Unit r} {j : Fin r'} (hj : j ∉ Set.range rm) :
    (embedFlat rm L x₀ x).regs j = x₀.regs j :=
  Function.extend_apply' _ _ _ hj

private theorem embedFlat_modifies {rm : Fin r → Fin r'} {L : ℕ}
    {x₀ : WordRAM.Data r'} {x : Data Unit r} :
    Modifies (Finset.range L) x₀.mem (embedFlat rm L x₀ x).mem :=
  fun _ ha => ite_eq_right (mt Finset.mem_range.mpr ha)

private theorem embedFlat_set {rm : Fin r → Fin r'} (hrm : rm.Injective) (L : ℕ)
    (x₀ : WordRAM.Data r') (x : Data Unit r) (d : Fin r) (v : ℕ) :
    (embedFlat rm L x₀ x).set (rm d) v = embedFlat rm L x₀ (x.set d v) :=
  (WordRAM.Data.extend_set hrm _ x₀ d v).symm

private theorem embedFlat_eq_of_agree {rm : Fin r → Fin r'} {L : ℕ}
    {x₀ : WordRAM.Data r'} {x : Data Unit r} (hrm : rm.Injective)
    (hregs : ∀ i, x₀.regs (rm i) = x.regs i)
    (hmem : ∀ a < L, x₀.mem a = (x.addressSpaces ()).mem a) :
    embedFlat rm L x₀ x = x₀ :=
  (congrArg (WordRAM.Data.extend rm · x₀)
    (WordRAM.Data.ext (funext fun i => (hregs i).symm)
      (funext fun a => if ha : a < L then (ite_eq_left ha).trans (hmem a ha).symm
        else ite_eq_right ha))).trans (WordRAM.Data.extend_comap hrm x₀)

private theorem embedFlat_cond {rm : Fin r → Fin r'} (hrm : rm.Injective) (L : ℕ)
    (x₀ : WordRAM.Data r') (cd : Cond r) (x : Data Unit r) :
    (cd.rename rm).Holds (embedFlat rm L x₀ x) ↔ cd.Holds ⟨x.regs, fun _ => 0⟩ := by
  rw [Cond.holds_rename, embedFlat, WordRAM.Data.comap_extend hrm]
  exact (cond_holds_congr_mem cd x.regs _).symm

/-! ## Deterministic lowering soundness -/

private structure BankShape (L W : ℕ) (x : Data Unit r) : Prop where
  frontier_eq : (x.addressSpaces ()).frontier = L
  width_eq : (x.addressSpaces ()).width = W

private abbrev MetaOk (w L W : ℕ) (rLen rW : Fin r') (x₀ : WordRAM.Data r')
    (c : Code σ B r) : Prop :=
  (∀ d, Atom.op (.addressSpaceLen d ()) ∈ c.ops → Fits w L → x₀.regs rLen = L) ∧
    (∀ d, Atom.op (.addressSpaceWidth d ()) ∈ c.ops → Fits w W → x₀.regs rW = W)

private theorem metaOk_of_subset {w L W : ℕ} {rLen rW : Fin r'} {x₀ : WordRAM.Data r'}
    {c₁ c₂ : Code σ B r} (hsub : ∀ a ∈ c₁.ops, a ∈ c₂.ops) (h : MetaOk w L W rLen rW x₀ c₂) :
    MetaOk w L W rLen rW x₀ c₁ :=
  ⟨fun d hm => h.1 d (hsub _ hm), fun d hm => h.2 d (hsub _ hm)⟩

private theorem opToFlat_execBounded (hfix : σ () ≤ .readWrite .fixed)
    {rm : Fin r → Fin r'} (hrm : rm.Injective) {rLen rW : Fin r'}
    (hrLen : rLen ∉ Set.range rm) (hrW : rW ∉ Set.range rm)
    {w L W : ℕ} {x₀ : WordRAM.Data r'} {o : Op σ B r} {x y : Data Unit r}
    (hsh : BankShape L W x) (hm : MetaOk w L W rLen rW x₀ (.op o))
    (heval : o.eval w x = some y) :
    BankShape L W y ∧
      ExecBounded w L (.op (opToFlat hfix rm rLen rW o))
        (embedFlat rm L x₀ x) (embedFlat rm L x₀ y) 1 := by
  obtain ⟨⟨_, hgrow, hshrink⟩, ⟨hfr, hwd⟩⟩ := And.intro hfix hsh
  have hcopy {d : Fin r} {src : Fin r'} {v : ℕ} (hs : (embedFlat rm L x₀ x).regs src = v) :
      ExecBounded (B := B) w L (.op (.copy (rm d) src))
        (embedFlat rm L x₀ x) (embedFlat rm L x₀ (x.set d v)) 1 := by
    simpa only [hs, embedFlat_set hrm] using ExecBounded.copy (B := B) (w := w) (L := L)
      (d := rm d) (s := src) (x := embedFlat rm L x₀ x)
  match o, hm, heval with
  | .const d v, _, heval =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp heval
    exact ⟨⟨hfr, hwd⟩, embedFlat_set hrm L x₀ x d v ▸ ExecBounded.const hf⟩
  | .copy _ s, _, heval =>
    obtain rfl := Option.some.inj heval
    exact ⟨⟨hfr, hwd⟩, hcopy (embedFlat_regs_apply hrm s)⟩
  | .alu _ d args, _, heval =>
    obtain ⟨v, ha, hp⟩ := Option.bind_eq_some_iff.mp heval
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp hp
    have hargs : (embedFlat rm L x₀ x).regs ∘ (rm ∘ args) = x.regs ∘ args :=
      funext fun k => embedFlat_regs_apply hrm (args k)
    exact ⟨⟨hfr, hwd⟩, embedFlat_set hrm L x₀ x d v ▸ ExecBounded.alu (by rwa [hargs]) hf⟩
  | .load d () a, _, heval =>
    obtain ⟨_, hr, hp⟩ := Option.bind_eq_some_iff.mp heval
    obtain ⟨ha, rfl⟩ := AddressSpace.read?_eq_some.mp hr
    obtain ⟨_, rfl⟩ := Data.put_eq_some.mp hp
    have haL : x.regs a < L := hsh.frontier_eq ▸ ha
    have hmemA : (embedFlat rm L x₀ x).mem (x.regs a) = _ := ite_eq_left haL
    refine ⟨⟨hfr, hwd⟩, ?_⟩
    simpa only [opToFlat, embedFlat_regs_apply hrm, hmemA, embedFlat_set hrm] using
      ExecBounded.load (B := B) (w := w) (L := L) (d := rm d) (a := rm a)
        (x := embedFlat rm L x₀ x) (by rwa [embedFlat_regs_apply hrm])
  | .store () _ a s, _, heval =>
    obtain ⟨_, hw, rfl⟩ := Option.map_eq_some_iff.mp heval
    obtain ⟨ha, _, rfl⟩ := AddressSpace.write?_eq_some.mp hw
    have haL : x.regs a < L := hsh.frontier_eq ▸ ha
    have hwr : (embedFlat rm L x₀ x).write (x.regs a) (x.regs s) = embedFlat rm L x₀
        (x.setAddressSpace () ⟨(x.addressSpaces ()).width, (x.addressSpaces ()).frontier,
          Function.update (x.addressSpaces ()).mem (x.regs a) (x.regs s)⟩) :=
      WordRAM.Data.ext rfl (funext fun b => by
        simp only [WordRAM.Data.write, embedFlat, WordRAM.Data.extend, Data.setAddressSpace,
          Function.update_self, Function.update_apply]
        split_ifs <;> first | rfl | omega)
    refine ⟨⟨by simpa only [Data.setAddressSpace, Function.update_self] using hsh.frontier_eq,
      by simpa only [Data.setAddressSpace, Function.update_self] using hsh.width_eq⟩, ?_⟩
    simpa only [opToFlat, embedFlat_regs_apply hrm, hwr] using
      ExecBounded.store (B := B) (w := w) (L := L) (a := rm a) (s := rm s)
        (x := embedFlat rm L x₀ x) (by rwa [embedFlat_regs_apply hrm])
  | .grow _ () ht, _, _ => exact nomatch hgrow ht
  | .shrink () ht, _, _ => exact nomatch hshrink ht
  | .addressSpaceLen d (), hm, heval =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp heval
    exact ⟨⟨hfr, hwd⟩, hcopy ((embedFlat_regs_of_notMem hrLen).trans
      ((hm.1 d List.mem_cons_self (hsh.frontier_eq ▸ hf)).trans hsh.frontier_eq.symm))⟩
  | .addressSpaceWidth d (), hm, heval =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp heval
    exact ⟨⟨hfr, hwd⟩, hcopy ((embedFlat_regs_of_notMem hrW).trans
      ((hm.2 d List.mem_cons_self (hsh.width_eq ▸ hf)).trans hsh.width_eq.symm))⟩

private theorem toFlat_execBounded_shape (hfix : σ () ≤ .readWrite .fixed)
    {rm : Fin r → Fin r'} (hrm : rm.Injective) {rLen rW : Fin r'}
    (hrLen : rLen ∉ Set.range rm) (hrW : rW ∉ Set.range rm)
    {w L W T : ℕ} {c : Code σ B r} {x : Data Unit r} {x₀ : WordRAM.Data r'}
    {post : Data Unit r → (Unit → ℕ) → Prop}
    (hsh : BankShape L W x) (hm : MetaOk w L W rLen rW x₀ c)
    (h : CodeExecPeak w c x post T) :
    ∃ y peak, post y peak ∧ BankShape L W y ∧
      ExecBounded w L (c.toFlat hfix rm rLen rW)
        (embedFlat rm L x₀ x) (embedFlat rm L x₀ y) T := by
  induction h with
  | skip hp => exact ⟨_, _, hp, hsh, 0, le_rfl, ExecBoundedExact.skip⟩
  | op heval hp =>
    obtain ⟨hsh', hex⟩ := opToFlat_execBounded hfix hrm hrLen hrW hsh hm heval
    exact ⟨_, _, hp, hsh', hex⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨y, p₁, hy, hsh₁, he₁⟩ := ih₁ hsh (metaOk_of_subset (fun _ => List.mem_append_left _) hm)
    obtain ⟨z, _, hz, hsh₂, he₂⟩ :=
      ih₂ y p₁ hy hsh₁ (metaOk_of_subset (fun _ => List.mem_append_right _) hm)
    exact ⟨z, _, hz, hsh₂, he₁.seq he₂⟩
  | branch_pos hc _ ih =>
    obtain ⟨y, p, hy, hsh', he⟩ := ih hsh (metaOk_of_subset (fun _ => List.mem_append_left _) hm)
    exact ⟨y, p, hy, hsh', ExecBounded.branch_pos ((embedFlat_cond hrm L x₀ _ _).mpr hc) he⟩
  | branch_neg hc _ ih =>
    obtain ⟨y, p, hy, hsh', he⟩ := ih hsh (metaOk_of_subset (fun _ => List.mem_append_right _) hm)
    exact ⟨y, p, hy, hsh', ExecBounded.branch_neg (mt (embedFlat_cond hrm L x₀ _ _).mp hc) he⟩
  | loop_exit hc hp =>
    exact ⟨_, _, hp, hsh, ExecBounded.loop_exit (mt (embedFlat_cond hrm L x₀ _ _).mp hc)⟩
  | loop_iter hc _ _ ihb ihl =>
    obtain ⟨y, p₁, hy, hsh₁, he₁⟩ := ihb hsh hm
    obtain ⟨z, _, hz, hsh₂, he₂⟩ := ihl y p₁ hy hsh₁ hm
    exact ⟨z, _, hz, hsh₂, ExecBounded.loop_iter ((embedFlat_cond hrm L x₀ _ _).mpr hc) he₁ he₂⟩
  | loopUntil_exit hc hp =>
    exact ⟨_, _, hp, hsh, Cslib.Program.ExecWithin.loopUntil_exit
      (I := boundedInstructionSet w L B r') ((embedFlat_cond hrm L x₀ _ _).mpr hc)⟩
  | loopUntil_iter hc _ _ ihb ihl =>
    obtain ⟨y, p₁, hy, hsh₁, he₁⟩ := ihb hsh hm
    obtain ⟨z, _, hz, hsh₂, he₂⟩ := ihl y p₁ hy hsh₁ hm
    exact ⟨z, _, hz, hsh₂, Cslib.Program.ExecWithin.loopUntil_iter
      (I := boundedInstructionSet w L B r') (mt (embedFlat_cond hrm L x₀ _ _).mp hc) he₁ he₂⟩
  | mono _ hpost hb ih =>
    obtain ⟨y, p, hy, hsh', he⟩ := ih hsh hm
    exact ⟨y, p, hpost y p hy, hsh', he.mono hb⟩

/-- **Zero-overhead deterministic lowering.** If `c` executes on a single fixed port of frontier `L`
within `T` steps, `c.toFlat hfix rm rLen rW` executes on any agreeing flat state `x₀` within the
same `T` steps with every memory access strictly below `L` and writes confined to `Finset.range L`.
The `rLen` and `rW` value hypotheses are required only when the corresponding instruction appears in
`c.ops` and its value fits in `w` bits. -/
theorem Code.toFlat_execBounded (hfix : σ () ≤ .readWrite .fixed)
    {rm : Fin r → Fin r'} (hrm : rm.Injective) {rLen rW : Fin r'}
    (hrLen : rLen ∉ Set.range rm) (hrW : rW ∉ Set.range rm)
    {w L T : ℕ} {c : Code σ B r} {x : Data Unit r} {x₀ : WordRAM.Data r'}
    {post : Data Unit r → (Unit → ℕ) → Prop}
    (hfr : (x.addressSpaces ()).frontier = L)
    (hregs : ∀ i, x₀.regs (rm i) = x.regs i)
    (hmem : ∀ a < L, x₀.mem a = (x.addressSpaces ()).mem a)
    (hLen : ∀ d, Atom.op (.addressSpaceLen d ()) ∈ c.ops → Fits w L → x₀.regs rLen = L)
    (hW : ∀ d, Atom.op (.addressSpaceWidth d ()) ∈ c.ops →
      Fits w (x.addressSpaces ()).width → x₀.regs rW = (x.addressSpaces ()).width)
    (h : CodeExecPeak w c x post T) :
    ∃ y peak, post y peak ∧
      ExecBounded w L (c.toFlat hfix rm rLen rW) x₀ (embedFlat rm L x₀ y) T ∧
      Modifies (Finset.range L) x₀.mem (embedFlat rm L x₀ y).mem := by
  obtain ⟨y, peak, hp, _, hex⟩ :=
    toFlat_execBounded_shape hfix hrm hrLen hrW ⟨hfr, rfl⟩ ⟨hLen, hW⟩ h
  exact ⟨y, peak, hp, by rwa [embedFlat_eq_of_agree hrm hregs hmem] at hex, embedFlat_modifies⟩

/-! ## Boundary witnesses -/

section Examples

private def exFlatSig : AddressSpaceSig Unit := fun () => .readWrite .fixed

-- `addressSpaceLen`, `addressSpaceWidth`, `size_toFlat`, and `ExecBounded.bounded` at `width < w`.
private example :
    let c : Code exFlatSig .exact 2 :=
      .seq (.op (.addressSpaceLen 0 ())) (.op (.addressSpaceWidth 1 ()))
    let rm : Fin 2 → Fin 4 := Fin.castLE (by decide)
    let flat := c.toFlat le_rfl rm 2 3
    let x₀ : WordRAM.Data 4 := ⟨![0, 0, 2, 4], fun a => [9, 15, 200].getD a 0⟩
    flat.size = 2 ∧ ¬flat.ReadsWidth ∧ ∃ z, ExecBounded 8 2 flat x₀ z 2 ∧
      z.regs 0 = 2 ∧ z.regs 1 = 4 ∧ z.Bounded 8 := by
  intro c rm flat x₀
  let x : Data Unit 2 := ⟨![0, 0], fun () => AddressSpace.ofList 4 [9, 15]⟩
  have hx₀ : x₀.Bounded 8 :=
    ⟨by decide, fun | 0 | 1 | 2 => by decide | _ + 3 => fits_zero 8⟩
  have h1 : CodeExecPeak (σ := exFlatSig) (B := .exact) 8 (.op (.addressSpaceLen 0 ())) x
      (fun y _ => y = x.set 0 2) 1 :=
    CodeExecPeak.op (y := x.set 0 2) (Data.put_eq_some.mpr ⟨by decide, rfl⟩) rfl
  have h2 : CodeExecPeak (σ := exFlatSig) (B := .exact) 8 (.op (.addressSpaceWidth 1 ()))
      (x.set 0 2) (fun y _ => y.regs 0 = 2 ∧ y.regs 1 = 4) 1 :=
    CodeExecPeak.op (y := (x.set 0 2).set 1 4) (Data.put_eq_some.mpr ⟨by decide, rfl⟩) ⟨rfl, rfl⟩
  have hcode : CodeExecPeak 8 c x (fun y _ => y.regs 0 = 2 ∧ y.regs 1 = 4) 2 :=
    h1.seq (post := fun y _ => y.regs 0 = 2 ∧ y.regs 1 = 4) (n₂ := 1) fun y _ hy => by
      subst hy
      exact h2
  have hrm : rm.Injective := Fin.castLE_injective (by decide)
  obtain ⟨y, _, ⟨hr0, hr1⟩, hex, _⟩ := Code.toFlat_execBounded (rLen := 2) (rW := 3) (L := 2)
    (x := x) (x₀ := x₀) le_rfl hrm
    (fun ⟨i, hi⟩ => absurd (congrArg Fin.val hi) (Nat.ne_of_lt i.isLt))
    (fun ⟨i, hi⟩ => absurd (congrArg Fin.val hi) (Nat.ne_of_lt (Nat.lt_succ_of_lt i.isLt)))
    rfl (fun | 0 | 1 => rfl)
    (fun a ha => by
      match a with
      | 0 | 1 => rfl
      | _ + 2 => omega)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hcode
  exact ⟨Code.size_toFlat .., mt (Code.readsWidth_toFlat ..).mp (by
      simp only [c, Code.readsWidth_seq, Code.readsWidth_op, not_or]
      exact ⟨id, id⟩),
    embedFlat rm 2 x₀ y, hex,
    (embedFlat_regs_apply hrm 0).trans hr0, (embedFlat_regs_apply hrm 1).trans hr1,
    hex.bounded hx₀⟩

-- Syntactic `hW` gate: `.skip` at `w = 8`, `L = 0`, `width = 8` with `rW = rLen = 0` holding `0`.
private example :
    let c : Code exFlatSig .exact 0 := .skip
    let flat := c.toFlat le_rfl Fin.elim0 0 0
    let x₀ : WordRAM.Data 1 := ⟨fun _ => 0, fun _ => 0⟩
    ∃ z, ExecBounded 8 0 flat x₀ z 0 ∧ z.regs 0 = 0 := by
  intro c flat x₀
  let x : Data Unit 0 := ⟨Fin.elim0, fun () => AddressSpace.empty 8⟩
  have hne : (0 : Fin 1) ∉ Set.range (Fin.elim0 : Fin 0 → Fin 1) := fun ⟨i, _⟩ => i.elim0
  obtain ⟨y, _, _, hex, _⟩ := Code.toFlat_execBounded (w := 8) (c := c) (x := x) (x₀ := x₀) le_rfl
    (fun i => i.elim0) hne hne rfl (fun i => i.elim0)
    (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ hm _ => absurd hm List.not_mem_nil) (fun _ hm _ => absurd hm List.not_mem_nil)
    (CodeExecPeak.skip (post := fun _ _ => True) trivial)
  exact ⟨embedFlat Fin.elim0 0 x₀ y, hex, embedFlat_regs_of_notMem hne⟩

end Examples

end Cslib.WordRAM.AddressSpace

end
