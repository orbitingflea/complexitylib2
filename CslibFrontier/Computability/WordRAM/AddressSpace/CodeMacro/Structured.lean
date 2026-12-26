/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro

/-!
# Structured execution lifting for direct-condition `CodeMacro`s

This module lifts structured `Cslib.WordRAM.AddressSpace.CodeExecPeak` derivations directly through
`Cslib.WordRAM.AddressSpace.CodeMacro.compileCode` whenever the macro translates register
conditions without setup or cleanup gadgets (`M.fCond = .direct test`). Unlike
`CodeMacro.Sound.compileCode_detReach`, the output stays a structured `CodeExecPeak` judgment so
callers can compose macro lowering with structured wrappers and downstream structured compilers
without assembling to flat `Program`s first.

The step budget scales by `S.c` (using `S.c_pos : 1 ≤ S.c` to absorb branch and loop control-flow
overhead), and target peak frontiers are bounded pointwise by `S.peakMap`. Neither `S.randOk` nor
`S.rand_sound` is used, so dead `Atom.rand` nodes in untaken branches are permitted.

All declarations are universe-polymorphic in the address-space index types. This module is original
library infrastructure and stays independent of `CslibFrontier.DataStructure`.

## Main results

* `Cslib.WordRAM.AddressSpace.CodeMacro.Sound.compileCode_execPeak`: structured deterministic
  lifting of `CodeExecPeak` through `CodeMacro.compileCode` under `CondLowering.direct`.
-/

public section

namespace Cslib.WordRAM.AddressSpace

universe u₁ u₂

namespace CodeMacro.Sound

variable {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁] [DecidableEq ι₂]
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ w₁ w₂ : ℕ}
  {M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂}

private theorem cond_iff_of_direct (S : M.Sound w₁ w₂) {test : Cond r₁ → Cond r₂}
    (hd : M.fCond = .direct test) {cd : Cond r₁} {x₁ : Data ι₁ r₁} {x₂ : Data ι₂ r₂}
    (hrel : S.dataRel x₁ x₂) :
    (test cd).Holds ⟨x₂.regs, fun _ => 0⟩ ↔ cd.Holds ⟨x₁.regs, fun _ => 0⟩ := by
  have hcs : CondLowering.Sound w₂ S.dataRel S.peakOk S.peakMap S.c (.direct test) :=
    Eq.ndrec (motive := CondLowering.Sound w₂ S.dataRel S.peakOk S.peakMap S.c) S.condSound hd
  cases hcs with
  | direct hiff => exact hiff hrel

private theorem join_execPeak (S : M.Sound w₁ w₂) {c₂ : Code σ₁ B₁ r₁}
    {mid post : Data ι₁ r₁ → (ι₁ → ℕ) → Prop} {n₂ : ℕ}
    (h₂ : ∀ y p₁, mid y p₁ →
      CodeExecPeak w₁ c₂ y (fun z p₂ => post z (fun t => max (p₁ t) (p₂ t))) n₂)
    (ih₂ : ∀ y p₁, mid y p₁ → ∀ {y₂}, S.dataRel y y₂ →
      (∀ z p₂, post z (fun t => max (p₁ t) (p₂ t)) → S.peakOk p₂) →
      CodeExecPeak w₂ (M.compileCode c₂) y₂
        (fun z₂ q₂ => ∃ z p₂, post z (fun t => max (p₁ t) (p₂ t)) ∧
          S.dataRel z z₂ ∧ q₂ ≤ S.peakMap p₂) (S.c * n₂))
    (hok : ∀ z p, post z p → S.peakOk p) :
    (∀ y p₁, mid y p₁ → S.peakOk p₁) ∧
      ∀ y₂ q₁, (∃ y p₁, mid y p₁ ∧ S.dataRel y y₂ ∧ q₁ ≤ S.peakMap p₁) →
        CodeExecPeak w₂ (M.compileCode c₂) y₂
          (fun z₂ q₂ => ∃ z p, post z p ∧ S.dataRel z z₂ ∧
            (fun t => max (q₁ t) (q₂ t)) ≤ S.peakMap p) (S.c * n₂) := by
  refine ⟨fun y p₁ hy => ?_, fun _ q₁ ⟨y, p₁, hy, hry, hq₁⟩ => ?_⟩
  · obtain ⟨z, _, hz⟩ := (h₂ y p₁ hy).exists_post
    exact S.peakOk_anti (fun _ => Nat.le_max_left _ _) (hok z _ hz)
  · refine (ih₂ y p₁ hy hry fun z _ hz =>
      S.peakOk_anti (fun _ => Nat.le_max_right _ _) (hok z _ hz)).mono ?_ le_rfl
    rintro _ q₂ ⟨z, p₂, hz, hrz, hq₂⟩
    exact ⟨z, fun t => max (p₁ t) (p₂ t), hz, hrz, fun t => Nat.max_le.mpr
      ⟨(hq₁ t).trans (S.peakMap_mono (fun _ => Nat.le_max_left _ _) t),
       (hq₂ t).trans (S.peakMap_mono (fun _ => Nat.le_max_right _ _) t)⟩⟩

/-- Lift a deterministic `CodeExecPeak` derivation through `M.compileCode` for a macro with direct
condition lowering (`M.fCond = .direct test`), multiplying the step budget by `S.c` (using
`S.c_pos : 1 ≤ S.c`) and bounding target peak frontiers pointwise by `S.peakMap`. Does not require
`S.randOk`, so dead `Atom.rand` nodes in untaken branches are permitted. -/
theorem compileCode_execPeak (S : M.Sound w₁ w₂) {test : Cond r₁ → Cond r₂}
    (hd : M.fCond = .direct test) {code : Code σ₁ B₁ r₁}
    {x₁ : Data ι₁ r₁} {x₂ : Data ι₂ r₂}
    {post : Data ι₁ r₁ → (ι₁ → ℕ) → Prop} {T : ℕ}
    (hops : ∀ o, Atom.op o ∈ code.ops → S.opOk o)
    (hrel : S.dataRel x₁ x₂)
    (h : CodeExecPeak w₁ code x₁ post T)
    (hok : ∀ y pk, post y pk → S.peakOk pk) :
    CodeExecPeak w₂ (M.compileCode code) x₂
      (fun y₂ pk₂ => ∃ y₁ pk₁, post y₁ pk₁ ∧ S.dataRel y₁ y₂ ∧ pk₂ ≤ S.peakMap pk₁)
      (S.c * T) := by
  have hc1 : 1 ≤ S.c := S.c_pos
  have hcond {cd a b} := cond_iff_of_direct S hd (cd := cd) (x₁ := a) (x₂ := b)
  have hadd (n k : ℕ) : S.c * n + k ≤ S.c * (n + k) :=
    (Nat.add_le_add_left ((Nat.one_mul k).symm.trans_le (Nat.mul_le_mul_right k hc1)) _).trans_eq
      (Nat.mul_add ..).symm
  have hadd2 (n₁ n₂ : ℕ) : S.c * n₁ + S.c * n₂ + 2 ≤ S.c * (n₁ + n₂ + 2) :=
    (congrArg (· + 2) (Nat.mul_add ..).symm).trans_le (hadd _ 2)
  have hmb {c' : Code σ₂ B₂ r₂} {u : Data ι₂ r₂} {P : Data ι₂ r₂ → (ι₂ → ℕ) → Prop} {a b : ℕ}
      (he : CodeExecPeak w₂ c' u P a) (hb : a ≤ b) : CodeExecPeak w₂ c' u P b :=
    he.mono (fun _ _ h => h) hb
  induction h generalizing x₂ with
  | skip hp => exact .skip ⟨_, _, hp, hrel, S.frontier_le hrel⟩
  | op heval hp =>
    exact (S.op_sound (hops _ List.mem_cons_self) hrel heval (hok _ _ hp)).mono
      (fun _ _ ⟨hr, hpk⟩ => ⟨_, _, hp, hr, hpk⟩) (Nat.mul_one _).ge
  | seq _ h₂ ih₁ ih₂ =>
    obtain ⟨hok₁, hcont⟩ := join_execPeak S h₂ (fun y p₁ hy {_} hr hk =>
      ih₂ y p₁ hy (fun _ ho => hops _ (List.mem_append_right _ ho)) hr hk) hok
    exact hmb ((ih₁ (fun _ ho => hops _ (List.mem_append_left _ ho)) hrel hok₁).seq hcont)
      (Nat.mul_add ..).ge
  | branch_pos hc _ ih =>
    simp only [compileCode, hd]
    exact hmb ((ih (fun _ ho => hops _ (List.mem_append_left _ ho)) hrel hok).branch_pos
      ((hcond hrel).mpr hc)) (hadd _ 1)
  | branch_neg hc _ ih =>
    simp only [compileCode, hd]
    exact hmb ((ih (fun _ ho => hops _ (List.mem_append_right _ ho)) hrel hok).branch_neg
      (mt (hcond hrel).mp hc)) (hadd _ 2)
  | loop_exit hc hp =>
    simp only [compileCode, hd]
    exact hmb (.loop_exit (mt (hcond hrel).mp hc) ⟨_, _, hp, hrel, S.frontier_le hrel⟩) (by omega)
  | loop_iter hc _ hl ihb ihl =>
    obtain ⟨hok₁, hcont⟩ := join_execPeak S hl (fun y p₁ hy {_} => ihl y p₁ hy hops) hok
    simp only [compileCode, hd] at hcont ⊢
    exact hmb ((ihb hops hrel hok₁).loop_iter ((hcond hrel).mpr hc) hcont) (hadd2 _ _)
  | loopUntil_exit hc hp =>
    simp only [compileCode, hd]
    exact hmb (.loopUntil_exit ((hcond hrel).mpr hc) ⟨_, _, hp, hrel, S.frontier_le hrel⟩)
      (by omega)
  | loopUntil_iter hc _ hl ihb ihl =>
    obtain ⟨hok₁, hcont⟩ := join_execPeak S hl (fun y p₁ hy {_} => ihl y p₁ hy hops) hok
    simp only [compileCode, hd] at hcont ⊢
    exact hmb ((ihb hops hrel hok₁).loopUntil_iter (mt (hcond hrel).mp hc) hcont) (hadd2 _ _)
  | mono _ hpost hb ih =>
    exact (ih hops hrel fun y p hp => hok y p (hpost y p hp)).mono
      (fun _ _ ⟨y, p, hp, hr, hpk⟩ => ⟨y, p, hpost y p hp, hr, hpk⟩) (Nat.mul_le_mul_left S.c hb)

end CodeMacro.Sound

end Cslib.WordRAM.AddressSpace

end
