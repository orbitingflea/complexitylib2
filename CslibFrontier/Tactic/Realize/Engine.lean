/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.Realize.Core
public meta import CslibFrontier.Tactic.Realize.Glue
public meta import CslibFrontier.Tactic.Realize.Call
public meta import CslibFrontier.Tactic.Realize.Normalize

/-!
# Structural lowering engine for `realize`

Walks `Memory.Prog` client syntax and synthesizes realization certificates across local calls,
linked free-monad sources (`realizeLiftM`), result maps (`realizeMap`), monadic binds
(`realizeBind`), `pure` returns, memory queries (`realizeQuery`), conditionals (`realizeBranch`),
optional-answer matches (`realizeOptionSplit`), runtime-bounded iteration (`realizeIterate`), and
guarded loops (`realizeWhile`).

## Main definitions

* `Cslib.Tactic.Realize.unfoldToClientForm`: bounded unfold-and-try-call dispatch loop.
* `Cslib.Tactic.Realize.stageQueryOperands`: live-word lookup or first-operand staging for
  `PFunctor.FreeM.lift` queries.
* `Cslib.Tactic.Realize.stageBranchCond` / `finishNativeBranch`: native comparison operand staging
  and `ite_cond_congr` program/domain transport for `ite` branches.
* `Cslib.Tactic.Realize.realizeProg`: top-level recursive realization engine.
-/

public meta section

namespace Cslib.Tactic.Realize

open Lean Meta Elab Tactic Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- Step outcome for simplifying a `bind` inside `PFunctor.FreeM.liftM`. -/
private inductive LiftMBindStep
  /-- Continue the `realizeLiftM` normalization loop with an updated source term. -/
  | cont (src : Expr)
  /-- Finish via a certified `Out`. -/
  | done (out : Out)

/-- Analyze the guard of `boundedWhile G step D n a`: return the native comparison constructor,
the live-word/state-word positions of its operands (`none` for a computed operand), any operand
that must be staged before the loop, and the source-to-native guard equivalence proof. -/
private def analyzeWhileGuard (atoms : Array Expr) (σ G D out : Expr) (l : Nat) :
    MetaM (Name × Option Nat × Option Nat × Option Expr × Expr) :=
  withLocalDeclD `a σ fun x => do
    let (kind, oa, ob, hg) ← parseGuard (mkApp2 G D x)
    let words := atoms ++ (← encodingAtoms out x l)
    let locate (o : Expr) : MetaM (Option Nat) := do
      if let some i ← findAtom words o then return some i
      if o.containsFVar x.fvarId! then
        throwError "realize: a loop guard compares words; the operand{indentExpr o}\n\
          depends on the loop state but is not one of its words"
      return none
    let (ia, ib) := (← locate oa, ← locate ob)
    let pre? ← match ia, ib with
      | none, none => throwError "realize: the loop guard{indentExpr (mkApp2 G D x)}\n\
          does not depend on the loop state"
      | none, _ => pure (some oa)
      | _, none => pure (some ob)
      | _, _ => pure none
    return (kind, ia, ib, pre?, ← mkLambdaFVars #[x] hg)

/-- Transport an `iterate` certificate's program, grade, and domain back to the client's original
step and loop environment `D`. -/
private def transportIterateClient (ctx : Ctx) (env : Env) (d σ body step D n a out : Expr)
    (hA hN hB : Out) (hq? : Option Expr) (captured : Bool) (proof safe work : Expr) :
    MetaM Out := do
  let nat := mkConst ``Nat
  let state := mkConst ``Memory.State
  let hbody ← withLocalDeclD `x σ fun x => do
    let lhs := mkApp body (← mkAppM ``Prod.mk #[d, x])
    let rhs := mkApp step (← mkAppM ``Prod.mk #[D, x])
    mkLambdaFVars #[x] (← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs rhs))
  let eq ← mkLambdaFVars #[d] (← mkAppOptM ``iterate_congr
    #[env.ty, σ, ← inferType D, body, step, d, D, hbody, n, a])
  let proof ← mkAppM ctx.comb.congr #[proof, eq]
  let pairTy ← mkAppM ``Prod #[← inferType D, σ]
  -- Keep the grade in the original loop's terms, including a captured environment.
  let (proof, work) ← if hq?.isSome then pure (proof, work) else do
    let (clientWork, hw) ← adaptLoopWork pairTy σ d D hB.work
    let work' ← withLocalDeclD `s state fun s => do
      mkLambdaFVars #[d, s] (← mkAppM ``iterationWork #[step, clientWork, D, n, a, s])
    let workEq ← withLocalDeclD `s state fun s => do
      let h ← mkAppOptM ``iterationWork_congr
        #[env.ty, σ, ← inferType D, body, step, hB.work, clientWork, d, D, hbody, hw, n, a, s]
      mkFunextN #[d, s] (← mkExpectedTypeHint h (← mkEq (work.beta #[d, s]) (work'.beta #[d, s])))
    pure (← transportField proof workEq 9, work')
  if !captured && !(← realizeOption realize.clientLoopDomains) then
    return { proof, output := out, safe, work }
  -- State the reached-state domain in the original loop's terms, as in `realizeWhile`.
  let clientSafe ← adaptLoopSafe pairTy d D hB.safe
  let safe' ← withLocalDeclD `w nat fun w => withLocalDeclD `s state fun s => do
    let pair ← mkAppM ``Prod.mk #[d, a]
    let sn ← reduceProjections (hN.safe.beta #[w, pair, s])
    let sl ← mkAppM ``iterationSafe #[step, clientSafe, w, D, n, a, s]
    mkLambdaFVars #[w, d, s] (mkAnd (hA.safe.beta #[w, d, s]) (mkAnd sn sl))
  let safeEq ← withLocalDeclD `w nat fun w => withLocalDeclD `s state fun s => do
    let hs ← withLocalDeclD `x σ fun x => withLocalDeclD `t state fun t => do
      let lhs := hB.safe.beta #[w, ← mkAppM ``Prod.mk #[d, x], t]
      let rhs := clientSafe.beta #[w, ← mkAppM ``Prod.mk #[D, x], t]
      mkLambdaFVars #[x, t] (← mkExpectedTypeHint (← mkAppOptM ``Iff.rfl #[lhs])
        (mkApp2 (mkConst ``Iff) lhs rhs))
    let h ← mkAppOptM ``iterationSafe_congr
      #[env.ty, σ, ← inferType D, body, step, hB.safe, clientSafe, w, d, D, hbody, hs, n, a, s]
    let pair ← mkAppM ``Prod.mk #[d, a]
    let sn ← reduceProjections (hN.safe.beta #[w, pair, s])
    let wrap ← withLocalDeclD `p (mkSort Level.zero) fun p =>
      mkLambdaFVars #[p] (mkAnd (hA.safe.beta #[w, d, s]) (mkAnd sn p))
    mkFunextN #[w, d, s] (← mkAppM ``congrArg #[wrap, ← mkAppM ``propext #[h]])
  let proof ← transportField proof safeEq 8
  return { proof, output := out, safe := safe', work }

/-- Transport a `boundedWhile` certificate's domain and work to the client's guard, step, and
loop environment `D` under the loop's valid history (`consequence_valid`, `whileSafe_imp`,
`whileWork_congr`). -/
private def transportWhileClient (ctx : Ctx) (envP : Env) (d Δ σ G inst step D n a body out : Expr)
    (cond bodyN e₀ guardIff : Expr) (hC? : Option Out) (hA hB : Out) (hq? : Option Expr)
    (h : Expr) : MetaM Out := do
  let nat := mkConst ``Nat
  let state := mkConst ``Memory.State
  let (gN, iN) ← withLocalDeclD `e envP.ty fun e => withLocalDeclD `a σ fun x => do
    let words ← mkAppM ``DFunLike.coe
      #[← mkAppM ``appendWords #[envP.input, out], ← mkAppM ``Prod.mk #[e, x]]
    let t ← mkAppM ``test #[cond, words]
    return (← mkLambdaFVars #[e, x] t,
      ← mkLambdaFVars #[e, x] (← synthInstance (← mkAppM ``Decidable #[t])))
  let (hgU, hgN, hbU, hbN) ← withLocalDeclD `a σ fun x => do
    let gU := mkApp2 G D x
    let gn := mkApp2 gN e₀ x
    let hgU ← mkExpectedTypeHint (guardIff.beta #[x]) (mkApp2 (mkConst ``Iff) gU gn)
    let bU := mkApp step (← mkAppM ``Prod.mk #[D, x])
    let bN := mkApp bodyN (← mkAppM ``Prod.mk #[e₀, x])
    let hbU ← mkExpectedTypeHint (← mkEqRefl bU) (← mkEq bU bN)
    return (← mkLambdaFVars #[x] hgU, ← mkLambdaFVars #[x] (← mkAppM ``Iff.symm #[hgU]),
      ← mkLambdaFVars #[x] hbU, ← mkLambdaFVars #[x] (← mkEqSymm hbU))
  let prog := (← instantiateMVars (← inferType h)).getArg! 5
  let eq ← mkLambdaFVars #[d] (← mkExpectedTypeHint
    (← mkAppOptM ``boundedWhile_congr #[envP.ty, Δ, σ, gN, iN, G, inst, bodyN, step, e₀, D,
      hgN, hbN, n, a])
    (← mkEq (mkApp prog d) body))
  let h ← mkAppM ctx.comb.congr #[h, eq]
  let pairTy ← mkAppM ``Prod #[Δ, σ]
  let safeB ← adaptLoopSafe pairTy e₀ D hB.safe
  let safe ← withLocalDeclD `w nat fun w => withLocalDeclD `s state fun s => do
    let spec ← mkAppM ``Memory.spec #[w]
    let valid ← mkAppM ``StateTransitionSpec.ValidHistory
      #[spec, s, ← mkAppM ``StateTransitionSpec.clientHistory #[spec, s, body]]
    let loop ← mkArrow valid
      (← mkAppOptM ``whileSafe #[Δ, σ, G, inst, step, safeB, w, D, n, a, s])
    let dom := mkAnd (← reduceProjections (hA.safe.beta #[w, e₀, s])) loop
    mkLambdaFVars #[w, d, s] <| match hC? with
      | some hC => mkAnd (hC.safe.beta #[w, d, s]) dom
      | none => dom
  let cv ← mkAppOptM ctx.comb.consequenceValid
    #[none, none, none, none, none, none, none, none, none, none, safe, h]
  let hsafeTy := (← whnf (← inferType cv)).bindingDomain!
  let hsafe ← withLocalDeclD `w nat fun w => withLocalDeclD `s state fun s => do
    forallBoundedTelescope (← instantiateForall hsafeTy #[w, d, s]) (some 4) fun hs goal => do
      let #[_, _, hv, hd] := hs | throwError "realize: internal error in the loop domain"
      let part (h : Expr) : MetaM (Expr × Expr) := do
        return (← mkAppM ``And.left #[h], ← mkAppM ``And.right #[h])
      let (hcs, rest) ← match hC? with
        | some _ => do let (p, q) ← part hd; pure (some p, q)
        | none => pure (none, hd)
      let (has, hloop) ← part rest
      let hsU ← withLocalDeclD `a σ fun x => withLocalDeclD `s state fun s' =>
        withLocalDeclD `hg (mkApp2 G D x) fun hg => do
          let hs := mkApp3 safeB w (← mkAppM ``Prod.mk #[D, x]) s'
          withLocalDeclD `h hs fun hh => do
            let hN := mkApp3 hB.safe w (← mkAppM ``Prod.mk #[e₀, x]) s'
            mkLambdaFVars #[x, s', hg, hh] (← mkExpectedTypeHint hh hN)
      let ws ← mkAppOptM ``whileSafe_imp #[Δ, envP.ty, σ, G, inst, gN, iN, step, bodyN, D, e₀,
        safeB, hB.safe, w, hgU, hbU, hsU, none, none, none, mkApp hloop hv]
      let dom ← mkAppM ``And.intro #[has, ws]
      let pf ← match hcs with
        | some p => mkAppM ``And.intro #[p, dom]
        | none => pure dom
      mkLambdaFVars (#[w, d, s] ++ hs) (← mkExpectedTypeHint pf goal)
  let proof := mkApp cv hsafe
  let work ← certificateWork ctx.comb proof
  if hq?.isSome then return { proof, output := out, safe, work }
  let (clientWork, hw) ← adaptLoopWork pairTy σ e₀ D hB.work
  let work' ← withLocalDeclD `s state fun s => do
    mkLambdaFVars #[d, s] (← mkAppOptM ``whileWork
      #[Δ, σ, G, inst, step, clientWork, D, n, a, s])
  let workEq ← withLocalDeclD `s state fun s => do
    let h ← mkAppOptM ``whileWork_congr
      #[envP.ty, Δ, σ, gN, iN, G, inst, bodyN, step, e₀, D, hB.work, clientWork,
        hgN, hbN, hw, n, a, s]
    mkFunextN #[d, s] (← mkExpectedTypeHint h (← mkEq (work.beta #[d, s]) (work'.beta #[d, s])))
  return { proof := ← transportField proof workEq 9, output := out, safe, work := work' }

/-- Lower a monadic bind `x >>= k` inside `PFunctor.FreeM.liftM interp src`, returning either a
reduced source expression to continue normalizing or a finished `Out`. -/
private def stepLiftMBind (ctx : Ctx) (P α β x k srcR : Expr)
    (mkLift : Expr → Expr → Expr) (congrFrom : Expr → Expr → TermElabM Out)
    (distributeIte : Expr → Expr → TermElabM Out)
    (splitLiftMBind : Expr → Expr → Expr → TermElabM Out) : TermElabM LiftMBindStep := do
  if ← matchesLocalCert ctx (mkLift β x) then
    return .done (← splitLiftMBind β x k)
  let xR ← whnfR x
  if let some a := pureArg? xR then
    return .cont (mkApp k a).headBeta
  if xR.isAppOfArity ``PFunctor.FreeM.lift 2 then
    return .cont (← mkAppOptM ``PFunctor.FreeM.liftBind #[P, α, xR.appArg!, k])
  if xR.isAppOfArity ``PFunctor.FreeM.liftBind 4 then
    let cont := xR.getArg! 3
    let domTy := (← whnf (← inferType cont)).bindingDomain!
    let cont' ← withLocalDeclD `u domTy fun u => do
      let bound ← mkAppOptM ``PFunctor.FreeM.bind #[P, β, α, (mkApp cont u).headBeta, k]
      mkLambdaFVars #[u] bound
    return .cont (← mkAppOptM ``PFunctor.FreeM.liftBind #[P, α, xR.getArg! 2, cont'])
  if xR.isAppOfArity ``ite 5 then
    let bindLift ← withLocalDeclD `p (xR.getArg! 0) fun p => do
      let bound ← mkAppOptM ``PFunctor.FreeM.bind #[P, β, α, p, k]
      mkLambdaFVars #[p] (mkLift α bound)
    return .done (← distributeIte xR bindLift)
  if let some (_, y, h) := bindArgs? xR then
    let eqInner ← mkAppM ``bind_assoc #[y, h, k]
    let some (_, _, innerRhs) := (← inferType eqInner).eq?
      | throwError "realize: internal error reassociating a linked bind"
    let liftWrap ← withLocalDeclD `q (← inferType srcR) fun q =>
      mkLambdaFVars #[q] (mkLift α q)
    return .done (← congrFrom (mkLift α innerRhs) (← mkAppM ``congrArg #[liftWrap, eqInner]))
  if let some xNext ← unfoldDefinition? xR then
    return .cont (← mkAppOptM ``PFunctor.FreeM.bind #[P, β, α, xNext.headBeta, k])
  return .done (← splitLiftMBind β x k)

/-- Unfold `body` for up to `fuel` steps (default `64`), probing `tryCall` on non-primitive heads
before and after `whnfR`, and stopping at the first head satisfying `isForm` (or when unfolding
stalls) to dispatch to `handleBody`. -/
def unfoldToClientForm {α : Type} (body : Expr) (isForm : Expr → Bool)
    (tryCall : Expr → TermElabM (Option α)) (handleBody : Expr → TermElabM α)
    (fuel : Nat := 64) : TermElabM α := do
  let mut body := body.headBeta
  for _ in [0:fuel] do
    if !isPrimitiveClientForm body then
      if let some out ← tryCall body then
        return out
    let bodyR ← whnfR body
    if bodyR != body && !isPrimitiveClientForm bodyR then
      if let some out ← tryCall bodyR then
        return out
    if isForm bodyR then
      return ← handleBody bodyR
    if let some next ← unfoldDefinition? bodyR then
      body := next.headBeta
    else
      return ← handleBody bodyR
  handleBody (← whnfR body)

/-- Locate the live-word `Fin env.k` indices for the argument slots `wordIdxs` of a primitive query
`body = PFunctor.FreeM.lift op`, or return a staged `pure x >>= fun r => lift op'` client in `prog`
(default `Memory.Prog`) for the first non-live operand. -/
def stageQueryOperands (env : Env) (atoms : Array Expr) (body op : Expr)
    (wordIdxs : Array Nat) (prog : Expr := mkConst ``Memory.Prog) :
    MetaM (Expr ⊕ Array Expr) := do
  let oa := op.getAppArgs
  let mut idx := #[]
  for j in wordIdxs do
    match ← findAtom atoms oa[j]! with
    | some i => idx := idx.push (← finLit env.k i)
    | none =>
      let rebuilt ← withLocalDeclD `r (mkConst ``Nat) fun r => do
        mkLambdaFVars #[r] (mkApp2 (mkConst ``PFunctor.FreeM.lift
          body.getAppFn.constLevels!) (body.getArg! 0) (mkAppN op.getAppFn (oa.set! j r)))
      return .inl (← bindPure oa[j]! rebuilt prog)
  return .inr idx

/-- Locate both live-word indices for the native comparison operands `(a, b)` of an `ite`
application `body`, or stage the first non-live operand in `prog` (default `Memory.Prog`) and
return the staged client together with the pointwise `ite_cond_congr` proof back to `body`. -/
def stageBranchCond (d body a b : Expr) (atoms : Array Expr)
    (prog : Expr := mkConst ``Memory.Prog) : MetaM ((Expr × Expr) ⊕ (Nat × Nat)) := do
  let ia? ← findAtom atoms a
  let ib? ← findAtom atoms b
  let (some ia, some ib) := (ia?, ib?) | do
    let c := body.getArg! 1
    let inst := body.getArg! 2
    let t := body.getArg! 3
    let e := body.getArg! 4
    let x := if ia?.isNone then a else b
    let rebuilt ← withLocalDeclD `r (mkConst ``Nat) fun r => do
      let c' ← if ia?.isNone then rebuildCond c r b else rebuildCond c a r
      mkLambdaFVars #[r] (← mkAppM ``ite #[c', t, e])
    let staged ← bindPure x rebuilt prog
    let canonical := (rebuilt.beta #[x]).headBeta
    let hc ← mkExpectedTypeHint (← mkEqRefl c) (← mkEq (canonical.getArg! 1) c)
    let eq ← mkLambdaFVars #[d] (← mkAppOptM ``ite_cond_congr
      #[body.getArg! 0, canonical.getArg! 1, c, canonical.getArg! 2, inst, t, e, hc])
    return .inl (staged, eq)
  return .inr (ia, ib)

/-- Build the native `Cond` and `test` guard for live-word indices `(ia, ib)` of an `ite`
application `body`, combine the branch certificates via `mkProof` (receiving `cond`, `nativeCond`,
`nativeInst`, and the `ite_cond_congr` builder), and transport both the program (via `congr`) and
the domain at slot `safeIdx` (default `8`, over `stateTy`, default `Memory.State`) back to the
client's guard and decidability instance. -/
def finishNativeBranch (env : Env) (d body : Expr) (kind : Name) (ia ib : Nat)
    (congr : Name) (safePos safeNeg : Expr)
    (mkProof : Expr → Expr → Expr → (Expr → Expr → Expr → MetaM Expr) → TermElabM Expr)
    (safeIdx : Nat := 8) (stateTy : Expr := mkConst ``Memory.State) :
    TermElabM (Expr × Expr) := do
  let c := body.getArg! 1
  let inst := body.getArg! 2
  let t := body.getArg! 3
  let e := body.getArg! 4
  let cond ← mkAppM kind #[← finLit env.k ia, ← finLit env.k ib]
  let nativeCond ← mkAppM ``test #[cond, ← mkAppM ``DFunLike.coe #[env.input, d]]
  let nativeInst ← synthInstance (← mkAppM ``Decidable #[nativeCond])
  let hc ← mkExpectedTypeHint (← mkEqRefl c) (← mkEq nativeCond c)
  let condCongr (α pos neg : Expr) : MetaM Expr :=
    mkAppOptM ``ite_cond_congr #[α, nativeCond, c, nativeInst, inst, pos, neg, hc]
  let proof ← mkProof cond nativeCond nativeInst condCongr
  let eq ← mkLambdaFVars #[d] (← condCongr (body.getArg! 0) t e)
  let proof ← mkAppM congr #[proof, eq]
  let nat := mkConst ``Nat
  let safe ← withLocalDeclD `w nat fun w => withLocalDeclD `s stateTy fun s => do
    mkLambdaFVars #[w, d, s] (mkApp5 (mkConst ``ite [Level.one]) (mkSort Level.zero) c inst
      (safePos.beta #[w, d, s]) (safeNeg.beta #[w, d, s]))
  let safeEq ← withLocalDeclD `w nat fun w => withLocalDeclD `s stateTy fun s => do
    mkFunextN #[w, d, s]
      (← condCongr (mkSort Level.zero) (safePos.beta #[w, d, s]) (safeNeg.beta #[w, d, s]))
  return (← transportField proof safeEq safeIdx, safe)

mutual

/-- Stage a computed pure value `a` with explicit output encoding `output`. -/
private partial def stageValue (ctx : Ctx) (eEnv : Env) (eD : Expr) (eAtoms : Array Expr)
    (a output : Expr) : TermElabM Out := do
  let body ← mkAppOptM ``Pure.pure #[mkConst ``Memory.Prog, none, none, a]
  realizeBody ctx eEnv eD eAtoms body (some output)

/-- Certify a client `prog : δ → Memory.Prog α` in the environment `env`. -/
partial def realizeProg (ctx : Ctx) (env : Env) (prog : Expr) (output? : Option Expr) :
    TermElabM Out :=
  withLocalDeclD `d env.ty fun d => do
    let atoms := env.atoms.map (·.beta #[d])
    let out ← unfoldToClientForm (prog.beta #[d]) isClientForm
      (fun b => tryRealizeCall ctx env d atoms b output? (stageValue ctx))
      (fun b => realizeBody ctx env d atoms b output?)
    return { out with proof := ← certify ctx env out.proof prog out.output out.safe out.work }

/-- Lower a mapped source `f <$> x` inside `PFunctor.FreeM.liftM interp src`, pushing the map
into `x` when possible or moving it out of the link (`PFunctor.FreeM.liftM_map`). -/
private partial def realizeLiftMMap (ctx : Ctx) (env : Env) (d body P m α interp srcR : Expr)
    (mkLift : Expr → Expr → Expr) (congrFrom : Expr → Expr → TermElabM Out)
    (output? : Option Expr) : TermElabM Out := do
  let f := srcR.appFn!.appArg!
  let x := srcR.appArg!
  let β ← resultType x
  let mut xR? : Option Expr := none
  let mut cur := x.headBeta
  for _ in [0:64] do
    if !isPrimitiveClientForm cur && (← matchesLocalCert ctx (mkLift β cur)) then break
    let curR ← whnfR cur
    if isPrimitiveClientForm curR || isClientMap curR then
      xR? := some curR
      break
    let some next ← unfoldDefinition? curR | break
    cur := next.headBeta
  if let some xR := xR? then
    if let some eq ← pushMap? (← whnfR (← inferType srcR)).appFn! srcR f xR then
      let some (_, _, rhs) := (← inferType eq).eq?
        | throwError "realize: internal error pushing a map into a linked source"
      let liftWrap ← withLocalDeclD `q (← inferType srcR) fun q =>
        mkLambdaFVars #[q] (mkLift α q)
      let eqStep ← mkAppM ``congrArg #[liftWrap, eq]
      return ← congrFrom (mkLift α (← Core.betaReduce rhs)) eqStep
  -- `liftM interp (f <$> x) = liftM interp x >>= pure ∘ f`, certified through `liftM interp x`
  let eqOut ← mkAppOptM ``PFunctor.FreeM.liftM_map
    #[P, m, none, none, none, none, f, interp, x]
  let some (_, lhs, mapped) := (← inferType eqOut).eq?
    | throwError "realize: internal error moving a map out of a linked source"
  let eqBind ← mkAppM ``PFunctor.FreeM.bind_pure_comp #[f, mapped.appArg!]
  let some (_, bindForm, _) := (← inferType eqBind).eq?
    | throwError "realize: internal error moving a map out of a linked source"
  unless ← isDefEq lhs body do
    throwError "realize: internal error moving a map out of a linked source"
  let eq ← mkExpectedTypeHint (← mkEqTrans eqBind (← mkEqSymm eqOut)) (← mkEq bindForm body)
  let out ← realizeBind ctx env d mapped.appArg! bindForm.appArg! output?
  return { out with proof := ← mkAppM ctx.comb.congr #[out.proof, ← mkLambdaFVars #[d] eq] }

/-- Certify a linked free-monad client `PFunctor.FreeM.liftM interp src` without unfolding `liftM`
to its recursor, preserving local certificate matches and closed-form memory states. -/
private partial def realizeLiftM (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body : Expr) (output? : Option Expr) : TermElabM Out := do
  let bArgs := body.getAppArgs
  let (P, m, α, instPure, instBind, interp) :=
    (bArgs[0]!, bArgs[1]!, bArgs[2]!, bArgs[3]!, bArgs[4]!, bArgs[5]!)
  let mkLift (ty src' : Expr) : Expr :=
    mkAppN body.getAppFn #[P, m, ty, instPure, instBind, interp, src']
  let congrFrom (rhs eqStep : Expr) : TermElabM Out := do
    let out ← realizeProg ctx env (← mkLambdaFVars #[d] rhs) output?
    let eq ← mkLambdaFVars #[d]
      (← mkExpectedTypeHint (← mkEqSymm eqStep) (← mkEq rhs body))
    return { out with proof := ← mkAppM ctx.comb.congr #[out.proof, eq] }
  let distributeIte (choice f : Expr) : TermElabM Out := do
    let eqStep ← mkAppOptM ``apply_ite #[choice.getArg! 0, mkApp m α, f,
      choice.getArg! 1, choice.getArg! 2, choice.getArg! 3, choice.getArg! 4]
    let some (_, _, rhs) := (← inferType eqStep).eq?
      | throwError "realize: internal error lifting a linked conditional"
    congrFrom rhs eqStep
  let splitLiftMBind (β x k : Expr) : TermElabM Out := do
    let eqStep ← mkAppOptM ``PFunctor.FreeM.liftM_bind #[P, m, none, interp, none, β, α, x, k]
    let contLift ← withLocalDeclD `u β fun u =>
      mkLambdaFVars #[u] (mkLift α (mkApp k u).headBeta)
    let rhs ← mkAppOptM ``Bind.bind #[m, instBind, β, α, mkLift β x, contLift]
    congrFrom rhs eqStep
  let mut src := bArgs[6]!.headBeta
  for i in [0:64] do
    let srcR ← whnfR src
    if (i != 0 || srcR != src) && !isPrimitiveClientForm srcR then
      if let some out ← tryRealizeCall ctx env d atoms (mkLift α srcR) output? (stageValue ctx) then
        return out
    if let some a := pureArg? srcR then
      let pureBody ← mkAppOptM ``Pure.pure #[m, instPure, α, a]
      return ← realizeBody ctx env d atoms pureBody output?
    if srcR.isAppOfArity ``PFunctor.FreeM.lift 2 then
      let op := srcR.appArg!
      let eqStep ← mkAppOptM ``PFunctor.FreeM.liftM_lift #[P, m, none, none, interp, op]
      return ← congrFrom (← normInterpOp ctx.basis d atoms (mkApp interp op) ctx.sims) eqStep
    if srcR.isAppOfArity ``PFunctor.FreeM.liftBind 4 then
      let first ← normInterpOp ctx.basis d atoms (mkApp interp (srcR.getArg! 2)) ctx.sims
      let cont := srcR.getArg! 3
      let domTy := (← whnf (← inferType cont)).bindingDomain!
      let contLift ← withLocalDeclD `u domTy fun u =>
        mkLambdaFVars #[u] (mkLift α (mkApp cont u).headBeta)
      return ← realizeBind ctx env d first contLift output?
    if srcR.isAppOfArity ``ite 5 then
      let liftFn ← withLocalDeclD `p (srcR.getArg! 0) fun p => mkLambdaFVars #[p] (mkLift α p)
      return ← distributeIte srcR liftFn
    if isClientMap srcR then
      return ← realizeLiftMMap ctx env d body P m α interp srcR mkLift congrFrom output?
    if let some (β, x, k) := bindArgs? srcR then
      match ← stepLiftMBind ctx P α β x k srcR mkLift congrFrom distributeIte splitLiftMBind with
      | .cont next => src := next; continue
      | .done out => return out
    if let some next ← unfoldDefinition? srcR then
      src := next.headBeta
    else
      break
  throwError "realize: unsupported linked client form{indentExpr (mkLift α src)}"

/-- Certify a primitive memory query `PFunctor.FreeM.lift op`, staging any non-live operand
first. -/
private partial def realizeQuery (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body : Expr) (output? : Option Expr) : TermElabM Out := do
  let op ← whnfR body.appArg!
  match ← stageQueryOperands env atoms body op (Array.range op.getAppArgs.size) with
  | .inl staged => realizeBody ctx env d atoms staged output?
  | .inr idx =>
    let input := env.input
    let kE := mkNatLit env.k
    let proof ← match op.getAppFn.constName? with
      | some ``Memory.Op.read =>
        mkAppOptM ctx.comb.read #[ctx.basis, env.ty, kE, input, idx[0]!]
      | some ``Memory.Op.write =>
        mkAppOptM ctx.comb.write #[ctx.basis, env.ty, kE, input, idx[0]!, idx[1]!]
      | some ``Memory.Op.alloc | some ``Memory.Op.allocDirty =>
        let rule := if op.getAppFn.isConstOf ``Memory.Op.alloc then ctx.comb.alloc
          else ctx.comb.allocDirty
        if ctx.exact then
          mkAppOptM rule #[env.ty, kE, input, idx[0]!]
        else if let some φ := ctx.exactSim? then
          mkAppM ctx.comb.mapSimulates #[← mkAppOptM rule #[env.ty, kE, input, idx[0]!], φ]
        else
          throwError "realize: allocation is certified in the exact basis;\n\
            supply a `Basis.exact.Simulates` witness or transfer with \
            `{ctx.comb.label}.mapSimulates`"
      | _ => throwError "realize: unsupported memory operation{indentExpr op}"
    let output ← checkOutput ctx.comb proof output?
    return { proof, output, safe := ← trueSafe env.ty, work := ← zeroWork env.ty }

/-- Certify a conditional `ite c t e`, lowering compound guards and staging non-live operands. -/
private partial def realizeBranch (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body : Expr) (output? : Option Expr) : TermElabM Out := do
  if (← cond? (body.getArg! 1)).isNone then
    if let some normalized ← normalizeBranch? body then
      let out ← realizeBody ctx env d atoms normalized.expr output?
      let eq ← mkLambdaFVars #[d] (← mkEqSymm (← normalized.getProof))
      return { out with proof := ← mkAppM ctx.comb.congr #[out.proof, eq] }
  let (kind, a, b) ← parseCond (body.getArg! 1)
  match ← stageBranchCond d body a b atoms with
  | .inl (staged, eq) =>
    let out ← realizeBody ctx env d atoms staged output?
    let proof ← contractStaged ctx.comb.congr out.proof
    return { out with proof := ← mkAppM ctx.comb.congr #[proof, eq] }
  | .inr (ia, ib) =>
    let out ← output?.getDM (encodingOf (← resultType body))
    let hp ← realizeProg ctx env (← mkLambdaFVars #[d] (body.getArg! 3)) (some out)
    let hn ← realizeProg ctx env (← mkLambdaFVars #[d] (body.getArg! 4)) (some out)
    let (proof, safe) ← finishNativeBranch env d body kind ia ib ctx.comb.congr hp.safe hn.safe
      fun cond nativeCond nativeInst condCongr => do
        if (← isZeroWork env.ty hp.work) && (← isZeroWork env.ty hn.work) then
          mkAppM ctx.comb.branch0 #[cond, hp.proof, hn.proof]
        else
          let nat := mkConst ``Nat
          let state := mkConst ``Memory.State
          let nativeWork ← withLocalDeclD `s state fun s => do
            mkLambdaFVars #[d, s] (← mkAppOptM ``ite
              #[nat, nativeCond, nativeInst, hp.work.beta #[d, s], hn.work.beta #[d, s]])
          let h ← absorbControl ctx.comb (← mkAppM ctx.comb.branch #[cond, hp.proof, hn.proof])
            nativeWork 2
          let workEq ← withLocalDeclD `s state fun s => do
            mkFunextN #[d, s] (← condCongr nat (hp.work.beta #[d, s]) (hn.work.beta #[d, s]))
          transportField h workEq 9
    return { proof, output := out, safe, work := ← certificateWork ctx.comb proof }

/-- Certify the body of a client for the environment variable `d`. -/
private partial def realizeBody (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body : Expr) (output? : Option Expr) : TermElabM Out := do
  -- linked free-monad source
  if body.isAppOfArity ``PFunctor.FreeM.liftM 7 then
    return ← realizeLiftM ctx env d atoms body output?
  if isClientMap body then return ← realizeMap ctx env d body output?
  -- sequencing
  if let some (_, m, f) := bindArgs? body then
    return ← realizeBind ctx env d m f output?
  if body.isAppOfArity ``PFunctor.FreeM.liftBind 4 then
    let m ← mkAppOptM ``PFunctor.FreeM.lift #[body.getArg! 0, body.getArg! 2]
    return ← realizeBind ctx env d m (body.getArg! 3) output?
  -- return
  if let some a := pureArg? body then
    let out ← output?.getDM (encodingOf (← resultType body))
    let saved ← saveState
    try
      return ← realizePure ctx env d atoms a out
    catch ex =>
      if ex.isInterrupt then throw ex
      saved.restore
      if let some normalized ← normalizePure? d atoms body then
        let out' ← realizeBody ctx env d atoms normalized.expr (some out)
        let eq ← mkLambdaFVars #[d] (← mkEqSymm (← normalized.getProof))
        return { out' with proof := ← mkAppM ctx.comb.congr #[out'.proof, eq] }
      throw ex
  -- memory queries
  if body.isAppOfArity ``PFunctor.FreeM.lift 2 then
    return ← realizeQuery ctx env d atoms body output?
  -- branching
  if body.isAppOfArity ``ite 5 then
    return ← realizeBranch ctx env d atoms body output?
  -- a guarded loop
  if body.isAppOfArity ``boundedWhile 8 then
    return ← realizeWhile ctx env d atoms body output?
  -- a runtime-bounded loop
  if body.isAppOfArity ``iterate 6 then
    return ← realizeIterate ctx env d atoms (body.getArg! 1) (body.getArg! 2) (body.getArg! 3)
      (body.getArg! 4) (body.getArg! 5) output?
  -- a `match` on an optional answer becomes a test of its presence tag
  let body ← Core.betaReduce body
  if let some r ← optionDiscr? d body then
    return ← realizeOptionSplit ctx env d atoms body r output?
  throwError "realize: unsupported client form{indentExpr body}\n\
    Expected `bind`, `map`, `pure`, a memory query, `if` on a word comparison,\n\
    a `match` on an optional answer, `iterate` or `boundedWhile`.\n\
    Write recursion on a runtime value as one of these loops."

/-- Certify a result map `f <$> p` or `p.map f`.

A map over a `bind`, `pure`, `if` or another map is pushed into the client
(`PFunctor.FreeM.map_bind`, `PFunctor.FreeM.map_pure`, `apply_ite`, `PFunctor.FreeM.comp_map`), so
only the returned values are mapped and the mapped-over answer needs no word encoding. A map over
a linked client `liftM interp src` moves into its source (`PFunctor.FreeM.liftM_map`), where
`realizeLiftM` pushes it further. A map over any other client (a certified method, a query or a
loop) is `p >>= pure ∘ f` (`PFunctor.FreeM.bind_pure_comp`) and reuses the certificate for
`p`. -/
private partial def realizeMap (ctx : Ctx) (env : Env) (d : Expr)
    (body : Expr) (output? : Option Expr) : TermElabM Out := do
  let f := body.appFn!.appArg!
  let m := body.appArg!
  -- Certify `rhs` and transport along `eq : body' = rhs`, where `body'` unfolds to `body`.
  let congrFrom (eq : Expr) : TermElabM Out := do
    let some (_, _, rhs) := (← inferType eq).eq?
      | throwError "realize: internal error rewriting a result map"
    let rhs ← Core.betaReduce rhs
    let out ← realizeProg ctx env (← mkLambdaFVars #[d] rhs) output?
    let eq ← mkLambdaFVars #[d] (← mkExpectedTypeHint (← mkEqSymm eq) (← mkEq rhs body))
    return { out with proof := ← mkAppM ctx.comb.congr #[out.proof, eq] }
  -- The client form of `m`, unless `m` is a call that a local certificate covers.
  let mut mR? : Option Expr := none
  if isPrimitiveClientForm m || !(← matchesLocalCert ctx m) then
    let mut cur := m.headBeta
    for _ in [0:64] do
      let curR ← whnfR cur
      if isClientForm curR then
        mR? := some curR
        break
      if !isPrimitiveClientForm curR && (← matchesLocalCert ctx curR) then break
      let some next ← unfoldDefinition? curR | break
      cur := next.headBeta
  if let some mR := mR? then
    if let some eq ← pushMap? (mkConst ``Memory.Prog) body f mR then
      return ← congrFrom eq
    -- A map over a linked client moves into its source (`PFunctor.FreeM.liftM_map`).
    if mR.isAppOfArity ``PFunctor.FreeM.liftM 7 then
      let eq ← mkEqSymm (← mkAppOptM ``PFunctor.FreeM.liftM_map
        #[mR.getArg! 0, mR.getArg! 1, none, none, none, none, f, mR.getArg! 5, mR.getArg! 6])
      let some (_, lhs, _) := (← inferType eq).eq? | throwError "realize: internal error"
      if ← isDefEq lhs body then
        return ← congrFrom eq
  let eq ← mkAppM ``PFunctor.FreeM.bind_pure_comp #[f, m]
  let some (_, bind, _) := (← inferType eq).eq?
    | throwError "realize: internal error expanding a result map"
  let out ← realizeBind ctx env d m bind.appArg! output?
  return { out with proof := ← mkAppM ctx.comb.congr #[out.proof, ← mkLambdaFVars #[d] eq] }

/-- Certify a client that matches on the optional answer `r`: it equals the branch on `r`'s
presence tag, with `r` replaced by `none` and by `some` of its payload. -/
private partial def realizeOptionSplit (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body r : Expr) (output? : Option Expr) : TermElabM Out := do
  let rTy ← whnfR (← inferType r)
  let enc ← encodingOf rTy
  let words ← mkAppM ``DFunLike.coe #[enc, r]
  let l ← encodingWidth enc
  let payloadTy ← whnfR rTy.appArg!
  let payload ← if payloadTy.isConstOf ``Nat then
      unless l == 2 do
        throwError "realize: expected a tag and payload encoding for{indentExpr r}"
      pure (mkApp words (← finLit l 1))
    else if let some (a, b) := payloadTy.app2? ``Prod then
      unless (← whnfR a).isConstOf ``Nat && (← whnfR b).isConstOf ``Nat do
        throwError "realize: optional matches support a word or a pair of words, \
          got{indentExpr rTy}"
      unless l == 3 do
        throwError "realize: expected a tag and two payload words for{indentExpr r}"
      mkAppM ``Prod.mk #[mkApp words (← finLit l 1), mkApp words (← finLit l 2)]
    else
      throwError "realize: optional matches support a word or a pair of words, \
          got{indentExpr rTy}"
  let tag := mkApp words (← finLit l 0)
  let cond ← mkEq tag (← mkNumeral (mkConst ``Nat) 0)
  let noneE ← mkAppOptM ``Option.none #[rTy.appArg!]
  let someE ← mkAppM ``Option.some #[payload]
  let bodyNone := body.replace fun e => if e == r then some noneE else none
  let bodySome := body.replace fun e => if e == r then some someE else none
  let rhs ← mkAppM ``ite #[cond, bodyNone, bodySome]
  let eq ← proveSplit d r (← mkForallFVars #[d] (← mkEq rhs body))
  let out ← realizeBody ctx env d atoms rhs output?
  let h ← certify ctx env out.proof (← mkLambdaFVars #[d] rhs) out.output out.safe out.work
  let proof ← mkAppM ctx.comb.congr #[h, eq]
  return { out with proof }

/-- Certify `iterate step D n a`: copy the initial state and fuel, then run over the whole
environment (`iterate_congr`). Retain iteration work unless a query pays for each iteration. -/
private partial def realizeIterate (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr)
    (σ step D n a : Expr) (output? : Option Expr) : TermElabM Out := do
  unless ctx.exact || ctx.exactSim?.isSome do
    throwError "realize: loops are certified in the exact basis; \
      supply a `Basis.exact.Simulates` witness"
  -- A loop environment that is not made of live words is computed once, before the loop, so its
  -- glue and domain are stated once: `iterate step D n a = pure D >>= fun e => iterate step e n a`.
  if (← realizeOption realize.stageLoopEnv) && D != d && !D.hasLooseBVars then
    if let some stage ← stageLoopEnv? atoms D fun e => mkAppM ``iterate #[step, e, n, a] then
      return ← realizeBody ctx env d atoms stage output?
  let out ← output?.getDM (encodingOf σ)
  let l ← encodingWidth out
  let envB ← extend env σ out l
  let captured := step.containsFVar d.fvarId!
  -- the body over the whole environment
  let body ← if D == d && !captured then pure step else
    withLocalDeclD `x envB.ty fun x => do
      let x1 ← mkAppM ``Prod.fst #[x]
      let x2 ← mkAppM ``Prod.snd #[x]
      let Dx := (← mkLambdaFVars #[d] D).beta #[x1]
      mkLambdaFVars #[x] (mkApp (step.replaceFVar d x1) (← mkAppM ``Prod.mk #[Dx, x2]))
  let hB ← realizeProg ctx envB body (some out)
  let hq? ← queryPayment? body envB.ty hB.work
  let hLoop ← if ctx.exact then
      match hq? with
      | some hq => mkAppM ctx.comb.iterate0 #[env.input, out, hB.proof, hq]
      | none => mkAppM ctx.comb.iterateRuntime #[env.input, out, hB.proof]
    else
      let some φ := ctx.exactSim? | throwError "realize: internal error, missing basis simulation"
      match hq? with
      | some hq => mkAppM ctx.comb.iterate0Sim #[φ, env.input, out, hB.proof, hq]
      | none => mkAppM ctx.comb.iterateRuntimeSim #[φ, env.input, out, hB.proof]
  -- the fuel, after the state, then the initial state
  let word ← encodingOf (mkConst ``Nat)
  let (hN, h2) ← withLocalDeclD `x envB.ty fun x => do
    let nx := (← mkLambdaFVars #[d] n).beta #[← mkAppM ``Prod.fst #[x]]
    let hN ← realizePure ctx envB x (envB.atoms.map (·.beta #[x])) nx word
    return (hN, ← bindPureProof ctx.comb x nx hN.proof hLoop)
  let hA ← realizePure ctx env d atoms a out
  let proof ← bindPureProof ctx.comb d a hA.proof h2
  let nat := mkConst ``Nat
  let state := mkConst ``Memory.State
  let safe ← withLocalDeclD `w nat fun w => withLocalDeclD `s state fun s => do
    let pair ← mkAppM ``Prod.mk #[d, a]
    let sn ← reduceProjections (hN.safe.beta #[w, pair, s])
    let sl ← mkAppM ``iterationSafe #[body, hB.safe, w, d, n, a, s]
    mkLambdaFVars #[w, d, s] (mkAnd (hA.safe.beta #[w, d, s]) (mkAnd sn sl))
  let progR ← mkLambdaFVars #[d] (← mkAppM ``iterate #[body, d, n, a])
  let work ← certificateWork ctx.comb proof
  let proof ← certify ctx env proof progR out safe work
  if D == d && !captured then return { proof, output := out, safe, work }
  transportIterateClient ctx env d σ body step D n a out hA hN hB hq? captured proof safe work

/-- Certify `boundedWhile G step D n a` for the environment variable `d`.

The guard becomes a native comparison of the live words and the state's words. An operand that
does not depend on the state, such as the `0` of `0 < r`, is computed first into one more live
word. The body runs over the environment and state, retaining `whileWork` unless its zero work
and initial query justify `while₀`. The cutoff `n` is a ghost bound: it is never computed.
The certificate is transported to the client's own guard, step and loop environment `D`
(`boundedWhile_congr`, `whileSafe_imp`), and the loop's domain may assume the loop's valid history
(`consequence_valid`), which `whileSafe_of_measure` uses. -/
private partial def realizeWhile (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body : Expr) (output? : Option Expr) : TermElabM Out := do
  let args := body.getAppArgs
  let (Δ, σ, G, inst, step, D, n, a) :=
    (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!)
  -- As for `iterate`: a loop environment not made of live words is computed once, before the
  -- loop, `boundedWhile G step D n a = pure D >>= fun e => boundedWhile G step e n a`.
  if (← realizeOption realize.stageLoopEnv) && D != d && !D.hasLooseBVars then
    if let some stage ← stageLoopEnv? atoms D fun e =>
        pure (mkAppN body.getAppFn (args.set! 5 e)) then
      return ← realizeBody ctx env d atoms stage output?
  let out ← output?.getDM (encodingOf σ)
  let l ← encodingWidth out
  let k := env.k
  let nat := mkConst ``Nat
  let (kind, posA, posB, pre?, guardIff) ← analyzeWhileGuard atoms σ G D out l
  let word ← encodingOf nat
  let envP ← if pre?.isSome then extend env nat word 1 else pure env
  let cmp := envP.k + l
  let pos (i? : Option Nat) : MetaM Expr := finLit cmp <| match i? with
    | none => k
    | some i => if i < k || pre?.isNone then i else i + 1
  let cond ← mkAppM kind #[← pos posA, ← pos posB]
  -- `X` at the loop environment `e`, whose first component is `d` when an operand is computed
  let atEnv (X e : Expr) : MetaM Expr := do
    return X.replaceFVar d (← if pre?.isSome then mkAppM ``Prod.fst #[e] else pure e)
  -- the body over the loop environment and the state, and the ghost cutoff
  let envB ← extend envP σ out l
  let (bodyN, cutoff) ← withLocalDeclD `y envB.ty fun y => do
    let e ← mkAppM ``Prod.fst #[y]
    let x ← mkAppM ``Prod.mk #[← atEnv D e, ← mkAppM ``Prod.snd #[y]]
    return (← mkLambdaFVars #[y] (mkApp (← atEnv step e) x), ← mkLambdaFVars #[y] (← atEnv n e))
  let hB ← realizeProg ctx envB bodyN (some out)
  let hq? ← queryPayment? bodyN envB.ty hB.work
  let hLoop ← match hq? with
    | some hq => mkAppM ctx.comb.while0 #[envP.input, out, cond, cutoff, hB.proof, hq]
    | none => mkAppM ctx.comb.whileBounded #[envP.input, out, cond, cutoff, hB.proof]
  -- the initial state, then the loop
  let (hA, h) ← withLocalDeclD `e envP.ty fun e => do
    let ae ← atEnv a e
    let hA ← realizePure ctx envP e (envP.atoms.map (·.beta #[e])) ae out
    return (hA, ← bindPureProof ctx.comb e ae hA.proof hLoop)
  -- the computed operand, then the initial state and the loop
  let (hC?, h, e₀) ← match pre? with
    | none => pure (none, h, d)
    | some c => do
      let hC ← realizePure ctx env d atoms c word
      pure (some hC, ← bindPureProof ctx.comb d c hC.proof h, ← mkAppM ``Prod.mk #[d, c])
  transportWhileClient ctx envP d Δ σ G inst step D n a body out cond bodyN e₀ guardIff
    hC? hA hB hq? h

/-- Certify `bind m f`: the first client, then the continuation over the extended environment. -/
private partial def realizeBind (ctx : Ctx) (env : Env) (d m f : Expr) (output? : Option Expr) :
    TermElabM Out := do
  let α ← resultType m
  let hP ← realizeProg ctx env (← mkLambdaFVars #[d] m) none
  let (env', q) ← bindContinuation env d f α hP.output
  let hQ ← realizeProg ctx env' q output?
  -- the reply and next memory in the client's terms, so that the domain is stated in them
  let (reply, next) ← withLocalDeclD `s (mkConst ``Memory.State) fun s => do
    let (r, s') ← replyState m s
    return (← mkLambdaFVars #[d, s] r, ← mkLambdaFVars #[d, s] s')
  let proof ← bindRun ctx.comb hP.proof hQ.proof reply next
  let safe ← withLocalDeclD `w (mkConst ``Nat) fun w =>
    withLocalDeclD `s (mkConst ``Memory.State) fun s => do
      let pair ← mkAppM ``Prod.mk #[d, reply.beta #[d, s]]
      let sq ← reduceProjections (hQ.safe.beta #[w, pair, next.beta #[d, s]])
      mkLambdaFVars #[w, d, s] (mkAnd (hP.safe.beta #[w, d, s]) sq)
  return { proof, output := hQ.output, safe, work := ← certificateWork ctx.comb proof }

end

end Cslib.Tactic.Realize

end
