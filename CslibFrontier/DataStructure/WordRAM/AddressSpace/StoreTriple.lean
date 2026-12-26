/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.AddressSpace.BitView
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Store
import CslibFrontier.Computability.WordRAM.Realization.Backend
import CslibFrontier.DataStructure.StateTransition.OfFn

/-!
# Framed correctness-and-cost triples over `Store.spec`

`StoreTriple` combines `StateTransitionSpec.CostHoare` on the unit-charge multi-port memory oracle
`Store.spec σ w` with the bit-level framing predicate `ModifiesStore` from
`CslibFrontier.DataStructure.WordRAM.AddressSpace.BitView`. It mirrors `Memory.FramedTriple` for
capability-indexed `Store.Prog σ` clients, keeping the port index type universe-polymorphic in
`ι : Type u` and result types in `Type`.

Because `Store.step` is independent of the CPU register width `w`, `storeTriple_iff` unfolds the
budget directly to `Store.cost p s ≤ c` (evaluated at `spec σ 0`). `StoreTriple.of_framedTriple`
lifts any non-allocating `Memory.FramedTriple` onto a writable port `t` of cell width `w` whose
allocated cells fit in `w` bits, preserving every other port verbatim and preserving whole-store
`AddressSpaceStore.Bounded` (including zero-fill at and above `(s t).frontier`) without requiring
`Fits w (s t).frontier`. All definitions and results are original library infrastructure.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple`: unit-charge `CostHoare` triple over
  `Store.spec σ w` bundled with `ModifiesStore F s s'`.

## Main results

* `Cslib.DataStructure.WordRAM.AddressSpace.Store.storeTriple_iff`: characterization along the
  unique deterministic run of `p` in terms of `ValidHistory`, `Store.cost`, `ModifiesStore`, and the
  postcondition.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.pure`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.read_bind`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.bind`: return, read-continuation, and
  footprint-widening sequential composition rules.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.StoreTriple.of_framedTriple`: lifting of a
  non-allocating flat `Memory.FramedTriple` onto a single writable port via `Store.onPort`.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace.Store

open Cslib.WordRAM (AddressSpaceSig AddressSpaceStore Fits fits_zero)

universe u

variable {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {α β : Type} {w : ℕ}

/-- Unit-charge `CostHoare` triple for `p : Prog σ α` from initial store `s` at CPU register width
`w`, bundled with bit-level store framing `ModifiesStore F s s'`. -/
abbrev StoreTriple (w : ℕ) (s : AddressSpaceStore ι) (p : Prog σ α) (c : ℕ)
    (F : StoreFootprint ι) (Q : α → AddressSpaceStore ι → Prop) : Prop :=
  (spec σ w).CostHoare (fun _ _ => 1) (· = s) p
    (fun a s' => ModifiesStore F s s' ∧ Q a s') (fun _ => c)

private theorem storeTotalCost_width (w : ℕ) (p : Prog σ α) (s : AddressSpaceStore ι) :
    (spec σ w).totalCost (fun _ _ => 1) s ((spec σ w).clientHistory s p) = cost p s := by
  dsimp only [cost]
  rw [StateTransitionSpec.totalCost_one, StateTransitionSpec.totalCost_one]
  exact congrArg (fun ((_, _, os) : α × AddressSpaceStore ι × List (Op σ)) => os.length)
    (StateTransitionSpec.runClient_ofFn_valid (step (σ := σ)) (valid w) (valid 0) s p)

/-- Unfold `StoreTriple` along the unique deterministic run of `p` from `s`. -/
theorem storeTriple_iff {s : AddressSpaceStore ι} {p : Prog σ α} {c : ℕ}
    {F : StoreFootprint ι} {Q : α → AddressSpaceStore ι → Prop} :
    StoreTriple w s p c F Q ↔
      (spec σ w).ValidHistory s ((spec σ w).clientHistory s p) ∧
      cost p s ≤ c ∧
      ModifiesStore F s ((spec σ w).clientState s p) ∧
      Q ((spec σ w).clientResult s p) ((spec σ w).clientState s p) := by
  rw [StoreTriple, StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  simp only [forall_eq, storeTotalCost_width]
  exact ⟨fun ⟨⟨hv, hm, hq⟩, hc⟩ => ⟨hv, hc, hm, hq⟩,
    fun ⟨hv, hc, hm, hq⟩ => ⟨⟨hv, hm, hq⟩, hc⟩⟩

namespace StoreTriple

/-- Returning a pure value costs `0` store operations and satisfies every footprint `F`. -/
theorem pure {s : AddressSpaceStore ι} {a : α} {F : StoreFootprint ι}
    {Q : α → AddressSpaceStore ι → Prop} (hQ : Q a s) :
    StoreTriple w s (Pure.pure a : Prog σ α) 0 F Q :=
  storeTriple_iff.mpr ⟨trivial, le_rfl,
    ⟨fun _ => rfl, fun _ _ => rfl, id, fun _ _ _ => rfl⟩, hQ⟩

/-- Prepend an in-bounds, `w`-fitting read of cell `a` on port `t` at unit cost without enlarging
the continuation's footprint. -/
theorem read_bind {s : AddressSpaceStore ι} {t : ι} {a c : ℕ}
    {k : ℕ → Prog σ α} {F : StoreFootprint ι} {Q : α → AddressSpaceStore ι → Prop}
    (ha : a < (s t).frontier) (hf : Fits w ((s t).mem a))
    (hk : StoreTriple w s (k ((s t).mem a)) c F Q) :
    StoreTriple w s (read t a >>= k) (c + 1) F Q := by
  obtain ⟨hv, hc, hm, hq⟩ := storeTriple_iff.mp hk
  exact storeTriple_iff.mpr ⟨⟨⟨ha, hf⟩, hv⟩,
    (Nat.add_le_add_left hc 1).trans_eq (Nat.add_comm 1 c), hm, hq⟩

/-- Sequentially compose two `StoreTriple`s, widening both footprints into `F` and absorbing the
sum of their budgets into `c`. -/
theorem bind {s : AddressSpaceStore ι} {p : Prog σ α} {q : α → Prog σ β}
    {c₁ c₂ c : ℕ} {F₁ F₂ F : StoreFootprint ι}
    {R : α → AddressSpaceStore ι → Prop} {Q : β → AddressSpaceStore ι → Prop}
    (hp : StoreTriple w s p c₁ F₁ R)
    (hq : ∀ a s', R a s' → StoreTriple w s' (q a) c₂ F₂ Q)
    (hF₁ : ∀ t, F₁.bits t ⊆ F.bits t) (hR₁ : F₁.resize ⊆ F.resize)
    (hF₂ : ∀ t, F₂.bits t ⊆ F.bits t) (hR₂ : F₂.resize ⊆ F.resize)
    (hc : c₁ + c₂ ≤ c) :
    StoreTriple w s (p >>= q) c F Q := by
  obtain ⟨hv₁, hc₁, hm₁, hR⟩ := storeTriple_iff.mp hp
  obtain ⟨hv₂, hc₂, hm₂, hQ⟩ := storeTriple_iff.mp (hq _ _ hR)
  refine storeTriple_iff.mpr ⟨(validHistory_bind w p q s).mpr ⟨hv₁, hv₂⟩, ?_, ?_, ?_⟩
  · change cost (p.bind q) s ≤ c
    rw [cost_bind, ← clientResult_width w p s, ← clientState_width w p s]
    omega
  · rw [StateTransitionSpec.clientState_bind]
    exact (hm₁.mono hF₁ hR₁).trans (hm₂.mono hF₂ hR₂)
  · rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]
    exact hQ

private theorem memFits_step {m : Memory.State} (hm : ∀ a, Fits w (m.mem a))
    {o : Memory.Op} (hv : Memory.valid w m o) : ∀ a, Fits w ((Memory.step m o).1.mem a) := by
  cases o with
  | read _ | allocDirty _ => exact hm
  | write b _ => exact (Memory.WellFormed.write (s := ⟨m.mem, 0⟩) ⟨fits_zero w, hm⟩ b hv.2).mem_fits
  | alloc _ => exact (Memory.WellFormed.clear (s := ⟨m.mem, 0⟩) ⟨fits_zero w, hm⟩ hv).mem_fits

/-- Lift a non-allocating flat `Memory.FramedTriple` onto writable port `t` via `Store.onPort`.
Because `Memory.Modifies` is frontier-monotone, `hfr` forces port `t`'s final frontier to equal
`(s t).frontier`; every port `q ≠ t` is unchanged verbatim, and `StoreFootprint.only {t}` preserves
whole-store boundedness (including zero-fill above `(s t).frontier`). -/
theorem of_framedTriple {s : AddressSpaceStore ι} (t : ι)
    (ht : (σ t).canWrite = true) {p : Memory.Prog α} {c : ℕ} {S : Set ℕ}
    {Q : α → Memory.State → Prop}
    (hw : (s t).width = w) (hmem : ∀ a < (s t).frontier, Fits w ((s t).mem a))
    (hft : Memory.FramedTriple w ⟨(s t).mem, (s t).frontier⟩ p c S Q)
    (hfr : ∀ a s', Q a s' → s'.frontier ≤ (s t).frontier) :
    StoreTriple w s (onPort t ht p) c (StoreFootprint.only {t}) fun a s' =>
      (∀ q, q ≠ t → s' q = s q) ∧
      Memory.Modifies S ⟨(s t).mem, (s t).frontier⟩ ⟨(s' t).mem, (s' t).frontier⟩ ∧
      Q a ⟨(s' t).mem, (s' t).frontier⟩ := by
  let ms : Memory.State := ⟨(s t).mem, (s t).frontier⟩
  obtain ⟨hv, hc, hmod, hQ⟩ := Memory.framedTriple_iff.mp hft
  have hfle : ((Memory.spec w).clientState ms p).frontier ≤ (s t).frontier := hfr _ _ hQ
  have hfeq : ((Memory.spec w).clientState ms p).frontier = (s t).frontier :=
    Nat.le_antisymm hfle hmod.1
  have hres := clientResult_onPort t ht w p s hw.ge hv hfle
  have hst := clientState_onPort t ht w p s hw.ge hv hfle
  have hms' : (⟨((Memory.spec w).clientState ⟨(s t).mem, (s t).frontier⟩ p).mem, (s t).frontier⟩ :
      Memory.State) = (Memory.spec w).clientState ⟨(s t).mem, (s t).frontier⟩ p :=
    Memory.State.ext rfl hfeq.symm
  refine storeTriple_iff.mpr ⟨(validHistory_onPort t ht w p s hw hmem hfle).mpr hv, ?_, ?_, ?_⟩
  · rw [cost_onPort t ht w p s hw.ge hv hfle]
    exact (Cslib.WordRAM.Realization.memoryCost_eq_totalCost w p ms).le.trans hc
  · rw [hst]
    refine ⟨fun q => ?_, fun q _ => ?_, fun hb q => ?_, fun q i hi => ?_⟩
    · by_cases hq : q = t
      · rw [hq, Function.update_self]
      · rw [Function.update_of_ne hq]
    · by_cases hq : q = t
      · rw [hq, Function.update_self]
      · rw [Function.update_of_ne hq]
    · by_cases hq : q = t
      · rw [hq, Function.update_self]
        have hf := Memory.invariant_clientState (P := fun m => ∀ a, Fits w (m.mem a))
          memFits_step (fun a => Eq.mp (congrArg (Fits · _) hw) ((hb t).mem_fits a)) hv
        have hz := Memory.invariant_clientState (s := ms) Memory.ZeroAbove.step (hb t).2 hv
        exact ⟨fun a _ => Eq.mpr (congrArg (Fits · _) hw) (hf a), fun a ha => hz a (hfle.trans ha)⟩
      · rw [Function.update_of_ne hq]
        exact hb q
    · have hne : q ≠ t := fun heq => hi (by
        simp only [StoreFootprint.only, Set.mem_ofPred_eq, Set.mem_singleton_iff, heq])
      rw [Function.update_of_ne hne]
  · rw [hres, hst]
    refine ⟨fun q hq => Function.update_of_ne hq _ _, ?_, ?_⟩
    · simpa only [Function.update_self, hms'] using hmod
    · simpa only [Function.update_self, hms'] using hQ

end StoreTriple

/-- Boundary witness at `w = 0` with non-fitting `frontier = 1` (`¬Fits 0 1`):
`StoreTriple.of_framedTriple` lifts `Memory.write 0 0` onto port `false`, preserving the width-`1`
second port `true` and whole-store `Bounded`, while reading port `true`'s cell `0` (holding `1`) at
CPU width `w = 0` fails `StoreTriple`. -/
private example :
    let sig : AddressSpaceSig Bool := fun | false => .readWrite .fixed | true => .readOnly
    let s : AddressSpaceStore Bool := fun
      | false => ⟨0, 1, fun _ => 0⟩
      | true => Cslib.WordRAM.AddressSpace.ofMem 1 1 (fun _ => 1)
    let p : Prog sig Unit := onPort (σ := sig) false rfl (Memory.write 0 0)
    ¬Fits 0 (s false).frontier ∧
    StoreTriple (σ := sig) 0 s p 1 (StoreFootprint.only {false})
      (fun _ s' => s' true = s true ∧ s'.Bounded) ∧
    ¬StoreTriple (σ := sig) 0 s (read (σ := sig) true 0) 1
      (StoreFootprint.only ∅) (fun _ _ => True) := by
  intro sig s p
  have hnf : ¬Fits 0 1 := show ¬(1 < 2 ^ 0) by decide
  have hft : Memory.FramedTriple 0 ⟨(s false).mem, (s false).frontier⟩
      (Memory.write 0 0) 1 {0} (fun _ s' => s'.frontier = 1) :=
    Memory.FramedTriple.write (w := 0) (s := ⟨fun _ => 0, 1⟩) (S := {0})
      (a := 0) (v := 0) Nat.zero_lt_one (fits_zero 0) (Set.mem_singleton 0) rfl
  have hof := StoreTriple.of_framedTriple (σ := sig) (w := 0) (s := s) false rfl rfl
    (fun _ _ => fits_zero 0) hft (fun _ _ hf => hf.le)
  obtain ⟨hv, hc, hms, hoth, -, -⟩ := storeTriple_iff.mp hof
  have hsb : s.Bounded := fun
    | false => ⟨fun _ _ => fits_zero 0, fun _ _ => rfl⟩
    | true => Cslib.WordRAM.AddressSpace.ofMem_bounded (w := 1) (fr := 1)
        (fun _ _ => show 1 < 2 ^ 1 by decide)
  refine ⟨hnf, storeTriple_iff.mpr ⟨hv, hc, hms, hoth true (by decide), hms.bounded hsb⟩,
    fun hbad => ?_⟩
  obtain ⟨⟨⟨-, hfit⟩, -⟩, -⟩ := storeTriple_iff.mp hbad
  exact hnf hfit

end Cslib.DataStructure.WordRAM.AddressSpace.Store

end
