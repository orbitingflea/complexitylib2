/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.Realize.Core

/-!
# Local method-certificate matching and argument wiring for `realize`

Reuses local realization certificates before unfolding a method implementation: matches method
calls against local certificates across structures, tuples, and finite word vectors
(`matchMethodCall`), statically reindexes live arguments (`wireCall`, `reindexCall`), and stages
non-live scalar coordinates inside wide composite arguments (`stageCallCoords`, `tryRealizeCall`).

## Main definitions

* `Cslib.Tactic.Realize.matchMethodCall`: match a certificate's `(envTy, method)` against a call.
* `Cslib.Tactic.Realize.localCerts` / `matchesLocalCert`: collect/probe local method certificates.
* `Cslib.Tactic.Realize.wireCall` / `tryRealizeCall`: reindex or stage arguments for local calls.
-/

public meta section

namespace Cslib.Tactic.Realize

open Lean Meta Elab Tactic Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- Expose tuple and pure data-structure projections to unification when a certificate packages
curried arguments. Structures carrying `Prop` proofs (such as `Fin` or `Subtype`) and other types
remain whole metavariables: no runtime value or proof witness is guessed. -/
private partial def callArgument (ty : Expr) : MetaM Expr := do
  let ty ← whnfR ty
  if !(← isProp ty) && (← isClass? ty).isNone then
    if let .const s us := ty.getAppFn then
      let env ← getEnv
      if isStructure env s then
        let ctor := getStructureCtor env s
        if ctor.numFields > 0 && ty.getAppNumArgs == ctor.numParams then
          if let some acc ← tryBacktrack? (do
            let ctorFn := mkAppN (mkConst ctor.name us) ty.getAppArgs
            let mut acc := ctorFn
            let mut remTy ← inferType ctorFn
            for _ in [0:ctor.numFields] do
              let .forallE _ dom body _ ← whnf remTy | return none
              if ← isProp dom then return none
              let field ← callArgument dom
              acc := mkApp acc field
              remTy := body.instantiate1 field
            return some acc) then
            return acc
  mkFreshExprMVar ty

/-- Recognize `Fin k → ℕ` for a concrete positive width `k`. -/
private def finVecWidth? (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnfR ty
  let .forallE _ dom body _ := ty | return none
  if body.hasLooseBVars then return none
  unless (← whnfR body).isConstOf ``Nat do return none
  let some n := (← whnfR dom).app1? ``Fin | return none
  let some k ← (evalNat (← whnf n)).run | return none
  if 1 ≤ k && k ≤ 32 then return some k
  return none

/-- Unify a certificate's method pattern `(envTy, method)` against `body`, trying `callArgument`
first and falling back to an explicit `![?x₀, …, ?x_{k-1}]` vector when `envTy` is `Fin k → ℕ`.
Aligns `DataStructure.link` and `PFunctor.FreeM.liftM` heads without unfolding the layout inside
`methods`. -/
def matchMethodCall (envTy method body : Expr) : MetaM (Option Expr) := do
  let tryWithArg (arg : Expr) (reduceVec : Bool) : MetaM (Option Expr) := do
    let mut called := (mkApp method arg).headBeta
    if reduceVec then called ← reduceFinVecApps called
    if called.isAppOfArity ``Cslib.DataStructure.link 5 &&
        body.isAppOfArity ``PFunctor.FreeM.liftM 7 then
      if let some c' ← unfoldDefinition? called then called := c'.headBeta
    let matched ← if called.getAppFn == body.getAppFn &&
        called.getAppNumArgs == body.getAppNumArgs then
        (called.getAppArgs.zip body.getAppArgs).allM fun (a, b) => do
          let a ← whnfR a
          let b ← whnfR b
          if (← isClass? (← inferType a)).isSome then
            withTransparency .default (isDefEq a b)
          else
            withReducible (isDefEq a b)
      else withReducible (isDefEq called body)
    unless matched do return none
    let arg ← instantiateMVars arg
    if arg.hasMVar then return none
    return some arg
  if let some res ← tryBacktrack? (do tryWithArg (← callArgument envTy) false) then
    return some res
  if let some fk ← finVecWidth? envTy then
    return ← tryBacktrack? do
      let mvars ← (List.range fk).mapM fun _ => mkFreshExprMVar (mkConst ``Nat)
      tryWithArg (← vecOf mvars) true
  return none

/-- Collect local hypotheses whose types match a realization judgment in the given basis (at
argument slot `basisIdx`, default `4`) and satisfy `keep` (default `true`). When `mapSim?` and
`sims` are supplied, certificates in a simulated basis `B₀` are also lifted via `mapSim?` and
appended after all native `basis` certificates, preserving context order within each group. -/
def localCerts (cert : Name) (arity : Nat) (basis : Expr)
    (mapSim? : Option Name := none) (sims : Array (Expr × Expr) := #[])
    (basisIdx : Nat := 4) (keep : Array Expr → MetaM Bool := fun _ => pure true) :
    MetaM (Array (Expr × Array Expr)) := do
  let mut direct := #[]
  let mut lifted := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars decl.type)
    unless ty.isAppOfArity cert arity do continue
    let args := ty.getAppArgs
    unless ← keep args do continue
    if ← withNewMCtxDepth (withReducible (isDefEq args[basisIdx]! basis)) then
      direct := direct.push (decl.toExpr, args)
    else if let some mapSim := mapSim? then
      for (srcB, φ) in sims do
        if ← withNewMCtxDepth (withReducible (isDefEq args[basisIdx]! srcB)) then
          if let some pf ← tryBacktrack? (do return some (← mkAppM mapSim #[decl.toExpr, φ])) then
            lifted := lifted.push (pf, args.set! basisIdx basis)
            break
  return direct ++ lifted

/-- Check whether `cand` matches any local method certificate in the active judgment and basis
(including certificates liftable along `ctx.sims`), without modifying metavariable state. -/
def matchesLocalCert (ctx : Ctx) (cand : Expr) : MetaM Bool := do
  (← localCerts ctx.comb.cert 10 ctx.basis (some ctx.comb.mapSimulates) ctx.sims).anyM
    fun (_, args) =>
      withNewMCtxDepth do return (← matchMethodCall args[2]! args[5]! cand).isSome

/-- Build a certificate for a call wired to the given live-word positions. -/
def wireCall (rule : Name) (env : Env) (d arg certificate encoding : Expr)
    (positions : Array Nat) : TermElabM Expr := do
  let k := positions.size
  let finK := mkApp (mkConst ``Fin) (mkNatLit k)
  let finEnv := mkApp (mkConst ``Fin) (mkNatLit env.k)
  let ix ← liftMetaM do vecOf (← positions.toList.mapM (finLit env.k)) finEnv
  let f ← mkLambdaFVars #[d] arg
  let hwTy ← withLocalDeclD `e env.ty fun e => withLocalDeclD `i finK fun i => do
    let lhs := mkApp (← mkAppM ``DFunLike.coe #[encoding, f.beta #[e]]) i
    let rhs := mkApp (← mkAppM ``DFunLike.coe #[env.input, e]) (mkApp ix i)
    mkForallFVars #[e, i] (← mkEq lhs rhs)
  let hw ← proveResult hwTy k
  mkAppM rule #[certificate, f, env.input, ix, hw]

/-- Wire a matched method's encoded argument to live words, retaining its domain. -/
private def reindexCall (comb : Combinators) (env : Env) (d arg certificate : Expr)
    (positions : Array Nat) : TermElabM Out := do
  let ty ← whnfR (← instantiateMVars (← inferType certificate))
  unless ty.isAppOfArity comb.cert 10 do
    throwError "realize: expected a `{comb.label}` method certificate{indentExpr ty}"
  let argClean ← etaContractStructures arg
  let args := ty.getAppArgs
  let proof ← wireCall comb.reindex env d argClean certificate args[6]! positions
  let safe ← withLocalDeclD `w (mkConst ``Nat) fun w =>
    withLocalDeclD `s (mkConst ``Memory.State) fun s => do
      mkLambdaFVars #[w, d, s] (← reduceProjections (args[8]!.beta #[w, argClean, s]))
  let work ← withLocalDeclD `s (mkConst ``Memory.State) fun s => do
    mkLambdaFVars #[d, s] (← reduceProjections (args[9]!.beta #[argClean, s]))
  return { proof, output := args[7]!, safe, work }

/-- Field argument range `[lo, hi)` of a structure, tuple, sigma or `Matrix.vecCons` constructor
application. -/
private def compositeFieldRange? (env : Environment) (e : Expr) : Option (Nat × Nat) :=
  if e.isAppOfArity ``Matrix.vecCons 4 then some (2, 4)
  else if e.isAppOfArity ``Matrix.vecEmpty 1 then some (0, 0)
  else if let some ctorName := e.getAppFn.constName? then
    match env.find? ctorName with
    | some (.ctorInfo ci) =>
      if isStructure env ci.induct && ci.numFields > 0 &&
          e.getAppNumArgs == ci.numParams + ci.numFields then
        some (ci.numParams, ci.numParams + ci.numFields)
      else none
    | _ => none
  else none

/-- Find the first non-live `ℕ`-valued expression inside a tuple/structure/vector argument spine.
Returns `none` when no `ℕ` leaf decomposes cleanly, letting the caller fall back to whole-argument
staging. -/
private partial def findMissingNatLeaf? (atoms : Array Expr) (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if let some (lo, hi) := compositeFieldRange? (← getEnv) e then
    let args := e.getAppArgs
    for i in [lo : hi] do
      if let some m ← findMissingNatLeaf? atoms args[i]! then return some m
    return none
  if (← whnfR (← inferType e)).isConstOf ``Nat && (← findAtom atoms e).isNone then
    return some e
  return none

/-- Replace every occurrence of `target` inside the tuple/structure/`Matrix.vecCons` spine of `e`
with `repl` (keeping type parameters untouched). -/
private partial def replaceNatLeaf (e target repl : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e == target then return repl
  if let some (lo, hi) := compositeFieldRange? (← getEnv) e then
    let mut args := e.getAppArgs
    for i in [lo : hi] do
      args := args.set! i (← replaceNatLeaf args[i]! target repl)
    return mkAppN e.getAppFn args
  return e

/-- Stage only the non-live `ℕ` coordinates inside a wide composite argument `arg` one word at a
time, carrying `positions` directly so live coordinates (e.g. a 36-word parameter record) are
never re-analyzed or copied. -/
private partial def stageCallCoords (comb : Combinators) (env : Env) (d : Expr) (atoms : Array Expr)
    (arg methodCert : Expr) (k : Nat) (coords : Array Expr) (positions : Array (Option Nat))
    (stage : Env → Expr → Array Expr → Expr → Expr → TermElabM Out)
    (natEnc : Expr) (fuel : Nat := 16) : TermElabM (Option Out) := do
  if positions.all Option.isSome then
    return some (← reindexCall comb env d arg methodCert (positions.map Option.get!))
  if fuel == 0 then return none
  let some missing ← findMissingNatLeaf? atoms arg | return none
  let missingWhnf ← whnf missing
  -- Ensure `missing` actually covers at least one currently-`none` coordinate slot.
  let mut matchedAny := false
  let mut newPositions := positions
  for i in [0:k] do
    if positions[i]!.isNone then
      if coords[i]! == missingWhnf ||
          (← withNewMCtxDepth (isDefEq coords[i]! missingWhnf)) then
        newPositions := newPositions.set! i (some env.k)
        matchedAny := true
  unless matchedAny do return none
  let hP ← stage env d atoms missing natEnc
  let env' ← extend env (mkConst ``Nat) natEnc 1 (idNat := true)
  let hQ? ← withLocalDeclD `x env'.ty fun x => do
    let x1 ← mkAppM ``Prod.fst #[x]
    let x2 ← mkAppM ``Prod.snd #[x]
    let argAtX1 := arg.replaceFVar d x1
    let missingAtX1 := missing.replaceFVar d x1
    let arg' ← replaceNatLeaf argAtX1 missingAtX1 x2
    if arg' == argAtX1 then return none
    unless ← isTypeCorrect arg' do return none
    let coords' := coords.map (·.replaceFVar d x1)
    let atoms' := env'.atoms.map (·.beta #[x])
    stageCallCoords comb env' x atoms' arg' methodCert k coords' newPositions
      stage natEnc (fuel - 1)
  let some hQ := hQ? | return none
  return some (← bindPureOut comb d missing hP hQ)

/-- Reuse a local method certificate before unfolding its body. Live arguments use static
wiring; otherwise a certified `pure` stage computes only the non-live scalar coordinates when the
argument decomposes along tuple/structure/vector constructors, falling back to whole-argument
staging in the callee's encoding. -/
def tryRealizeCall (ctx : Ctx) (env : Env) (d : Expr) (atoms : Array Expr)
    (body : Expr) (output? : Option Expr)
    (stage : Env → Expr → Array Expr → Expr → Expr → TermElabM Out) :
    TermElabM (Option Out) := do
  for (certExpr, args) in
      ← localCerts ctx.comb.cert 10 ctx.basis (some ctx.comb.mapSimulates) ctx.sims do
    if let some out ← tryBacktrack? (do
      let some arg ← matchMethodCall args[2]! args[5]! body | return none
      discard <| checkOutput ctx.comb certExpr output?
      let k ← encodingWidth args[6]!
      let coords ← encodingAtoms args[6]! arg k
      let positions ← coords.mapM fun a => liftMetaM (findAtom atoms a)
      if positions.all Option.isSome then
        return some (← reindexCall ctx.comb env d arg certExpr (positions.map Option.get!))
      -- Stage only the non-live `ℕ` leaves when `arg` decomposes along tuple/structure/vector
      -- constructors (e.g. a 36-word `DictParams` or `Fin k → ℕ` vector with live coordinates).
      if k > 1 || !(arg.isFVar || arg.isAppOf ``Prod.fst || arg.isAppOf ``Prod.snd) then
        if let some out ← tryBacktrack? (do
            let natEnc ← encodingOf (mkConst ``Nat)
            stageCallCoords ctx.comb env d atoms arg certExpr k
              coords positions stage natEnc (fuel := max 16 k)) then
          return some out
      -- Fallback: stage the typed argument in the callee's input encoding.
      let argClean ← etaContractStructures arg
      let hP ← stage env d atoms argClean args[6]!
      let env' ← extend env args[2]! args[6]! k
      let hQ ← withLocalDeclD `x env'.ty fun x => do
        reindexCall ctx.comb env' x (← mkAppM ``Prod.snd #[x]) certExpr
          ((Array.range k).map (env.k + ·))
      return some (← bindPureOut ctx.comb d argClean hP hQ)) then
      return some out
  return none

end Cslib.Tactic.Realize

end
