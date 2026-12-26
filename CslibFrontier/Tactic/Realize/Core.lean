/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
public import CslibFrontier.Computability.WordRAM.Realization.Reindex
public import CslibFrontier.Computability.WordRAM.Realization.Consequence
public import CslibFrontier.Computability.WordRAM.Realization.QueryPaid
public import CslibFrontier.Computability.WordRAM.Realization.Simulates

/-!
# Core data structures, options, encoding utilities, and proof builders for `realize`

Provides the shared meta-level foundation used across all `CslibFrontier.Tactic.Realize.*`
submodules, `RealizeRand`, and `RealizeStore`: the `Combinators` judgment descriptor, `realize.*`
options, live-word environment (`Env`/`Out`/`Ctx`), projection and finite-vector normalization
(`reduceProjections`, `etaContractStructures`), word-encoding atom extraction (`encodingWidth`,
`encodingAtoms`, `findAtom`), and certificate assembly/transport helpers (`bindZeroRun`, `bindRun`,
`bindPureOut`, `adaptLoopSafe`, `adaptLoopWork`, `bindContinuation`).

## Main definitions

* `Cslib.Tactic.Realize.Combinators` / `unboundedCombinators`: judgment-parametric combinator set.
* `Cslib.Tactic.Realize.realizeOption`: read a `realize.*` option with an optional unset default.
* `Cslib.Tactic.Realize.Env` / `Out` / `Ctx` / `mkInitialEnvCtx`: realization state records.
* `Cslib.Tactic.Realize.encodingWidth` / `encodingAtoms` / `findAtom`: live-word tracking.
* `Cslib.Tactic.Realize.reduceProjections` / `etaContractStructures`: projection normalizers.
* `Cslib.Tactic.Realize.detPure` / `bindPure` / `contractStaged`: deterministic client `pure`
  staging and `pure_bind` contraction helpers.
* `Cslib.Tactic.Realize.bindZeroRun` / `bindRun` / `bindPureProof` / `bindPureOut` /
  `bindContinuation`: monadic certificate composition helpers.
-/

public meta section

namespace Cslib.Tactic.Realize

open Lean Meta Elab Tactic Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- Proof-combinator names parameterizing `elabRealize` over `Realizes` or `RealizesBounded`. -/
structure Combinators where
  /-- Display label for error messages (`"Realizes"` or `"RealizesBounded"`). -/
  label : String
  /-- The 10-argument realization predicate. -/
  cert : Name
  /-- Consequence, congruence, reindexing, constant-factor absorption, and simulation transport. -/
  (consequenceWork consequenceValid congr reindex monoMul mapSimulates : Name)
  /-- Pure return and monadic bind rules. -/
  (pure0 bind0OfRun bind : Name)
  /-- Primitive memory-operation rules. -/
  (read write alloc allocDirty : Name)
  /-- Conditional branch rules. -/
  (branch0 branch : Name)
  /-- Bounded iteration (exact and simulated) and `boundedWhile` loop rules. -/
  (iterate0 iterateRuntime iterate0Sim iterateRuntimeSim while0 whileBounded : Name)

/-! ### Options

Each refinement of the presentation of goals can be switched off, for instance with
`set_option realize.hoistBranchGoals false in`, to recover the earlier statement. -/

/-- Turn on every refinement below. -/
register_option realize.tidy : Bool := {
  defValue := false
  descr := "realize: turn on every refinement of loops and goals (the `realize.*` options)"
}

/-- Whether the refinement `o` is on, by itself or through `realize.tidy`. When `o` is not
explicitly set, `defVal` is used in place of `o.defValue`. -/
def realizeOption (o : Lean.Option Bool) (defVal : Bool := o.defValue) : CoreM Bool := do
  let opts ← getOptions
  return (if opts.contains o.name then o.get opts else defVal) || realize.tidy.get opts

/-- Compute a loop environment that is not made of live words once, before the loop. -/
register_option realize.stageLoopEnv : Bool := {
  defValue := false
  descr := "realize: compute a loop's environment once, before the loop"
}

/-- State loop domains and grades for the client's own loop step and environment. -/
register_option realize.clientLoopDomains : Bool := {
  defValue := true
  descr := "realize: state loop domains and grades for the client's own step and environment"
}

/-- Derive query-paid loop control from the body's syntax, through certified calls. -/
register_option realize.queryPaidCalls : Bool := {
  defValue := true
  descr := "realize: prove that a loop body queries on every path from its syntax"
}

/-- State entry goals with named projections, as user hypotheses are. -/
register_option realize.namedProjections : Bool := {
  defValue := true
  descr := "realize: state entry goals with named projections instead of raw ones"
}

/-- State a condition required identically by both alternatives of an `if` once. -/
register_option realize.hoistBranchGoals : Bool := {
  defValue := false
  descr := "realize: state a condition common to both branches of an `if` once"
}

/-- Close an entry goal that is a conjunct of the requested domain `h`. -/
register_option realize.closeFromDomain : Bool := {
  defValue := false
  descr := "realize: close entry goals that are conjuncts of the requested domain"
}

/-- Close entry goals about numerals only (`2 ≠ 0`) by `decide`, and randomized conditions
`∀ a s', … → True`. -/
register_option realize.closeNumerals : Bool := {
  defValue := false
  descr := "realize: close entry goals about numerals only, or trivially true, by `decide`"
}

/-- Combinator bundle for ordinary `Realizes` goals. -/
def unboundedCombinators : Combinators where
  label := "Realizes"
  cert := ``Realizes
  consequenceWork := ``Realizes.consequence_work
  consequenceValid := ``Realizes.consequence_valid
  congr := ``Realizes.congr
  reindex := ``Realizes.reindex
  monoMul := ``Realizes.mono_mul
  mapSimulates := ``Realizes.mapSimulates
  pure0 := ``Realizes.pure₀
  bind0OfRun := ``Realizes.bind₀_of_run
  bind := ``Realizes.bind
  read := ``Realizes.read
  write := ``Realizes.write
  alloc := ``Realizes.alloc
  allocDirty := ``Realizes.allocDirty
  branch0 := ``Realizes.branch₀
  branch := ``Realizes.branch
  iterate0 := ``Realizes.iterate₀
  iterateRuntime := ``Realizes.iterateRuntime
  iterate0Sim := ``Realizes.iterate₀_of_simulates
  iterateRuntimeSim := ``Realizes.iterateRuntime_of_simulates
  while0 := ``Realizes.while₀
  whileBounded := ``Realizes.whileBounded

/-- Run `act`, rolling back state and returning `none` on `none` or non-interrupt errors. -/
def tryBacktrack? {m : Type → Type} {s α : Type} [Monad m] [MonadExcept Exception m]
    [MonadBacktrack s m] (act : m (Option α)) : m (Option α) := do
  let saved ← saveState
  try
    let res ← act
    if res.isNone then restoreState saved
    return res
  catch ex =>
    if ex.isInterrupt then throw ex
    restoreState saved
    return none

/-- The live words of a realization environment. -/
structure Env where
  /-- The environment type. -/
  ty : Expr
  /-- The number of live words. -/
  k : Nat
  /-- The encoding `ty ↪ (Fin k → ℕ)`. -/
  input : Expr
  /-- `atoms[i]` is `fun d => input d i` in weak-head normal form. -/
  atoms : Array Expr

/-- A certificate built by `realize`. -/
structure Out where
  /-- A proof of the active realization predicate on `(B, prog, input, output, safe, work)`. -/
  proof : Expr
  /-- The output encoding. -/
  output : Expr
  /-- The domain `fun w d s => …`, in the client's terms, definitionally equal to the proof's. -/
  safe : Expr
  /-- The local work in the client's terms, definitionally equal to the proof's. -/
  work : Expr

/-- The active combinator bundle, target basis, exact/standard flags, and any local basis
simulations into the target basis. -/
structure Ctx where
  /-- Proof combinators for the active realization judgment. -/
  comb : Combinators
  /-- The basis. -/
  basis : Expr
  /-- Whether the basis is `.exact`. -/
  exact : Bool
  /-- Whether the basis is `.standard`. -/
  standard : Bool
  /-- Local `Basis.exact.Simulates B` witness (direct, or composed from `standardSim?`). -/
  exactSim? : Option Expr := none
  /-- Local `Basis.standard.Simulates B` witness. -/
  standardSim? : Option Expr := none
  /-- Local `(B₀, φ)` witnesses with `φ : B₀.Simulates B` for lifting certificates into `B`. -/
  sims : Array (Expr × Expr) := #[]

/-- `(i : Fin n)` as a numeral. -/
def finLit (n i : Nat) : MetaM Expr :=
  mkNumeral (mkApp (mkConst ``Fin) (mkNatLit n)) i

/-- Evaluate a literal `Fin` index to `Nat` when concrete. -/
private def evalFinLit? (idx : Expr) : MetaM (Option Nat) := do
  if idx.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := (idx.getArg! 1).rawNatLit? then return some n
  let idx' ← whnf idx
  if idx'.isAppOfArity ``Fin.mk 3 then
    return ← (evalNat (idx'.getArg! 1)).run
  return none

/-- Extract the `j`-th element of a `Matrix.vecCons` spine `![x₀, …, x_{k-1}]`. -/
private def extractVecElem? (vec : Expr) : Nat → Option Expr
  | 0 => if vec.isAppOfArity ``Matrix.vecCons 4 then some (vec.getArg! 2) else none
  | j + 1 =>
    if vec.isAppOfArity ``Matrix.vecCons 4 then extractVecElem? (vec.getArg! 3) j else none

/-- Reduce a single `(![x₀, …, x_{k-1}] j)` application when `j` is a concrete `Fin` index. -/
private def reduceVecApp? (sub : Expr) : MetaM (Option Expr) := do
  unless sub.isApp do return none
  let fn := sub.appFn!
  unless fn.isAppOfArity ``Matrix.vecCons 4 do return none
  let some j ← evalFinLit? sub.appArg! | return none
  return extractVecElem? fn j

/-- Reduce `(![x₀, …, x_{k-1}] j)` applications on concrete `Fin` indices. -/
def reduceFinVecApps (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun sub => do
    if let some elem ← reduceVecApp? sub then return .done elem
    return .continue)

/-- The number of words of an encoding `α ↪ (Fin l → ℕ)`. -/
def encodingWidth (enc : Expr) : MetaM Nat := do
  let ty ← instantiateMVars (← inferType enc)
  let some (_, tgt) := ty.app2? ``Function.Embedding
    | throwError "realize: expected an encoding `α ↪ (Fin l → ℕ)`, got{indentExpr ty}"
  let .forallE _ dom _ _ ← whnf tgt
    | throwError "realize: expected an encoding `α ↪ (Fin l → ℕ)`, got{indentExpr ty}"
  let some n := (← whnf dom).app1? ``Fin
    | throwError "realize: expected an encoding `α ↪ (Fin l → ℕ)`, got{indentExpr ty}"
  let n ← instantiateMVars n
  if let some l ← (evalNat n).run then return l
  let some l ← (evalNat (← whnf n)).run
    | throwError "realize: the encoding width is not a numeral in{indentExpr ty}"
  return l

/-- The atoms of `enc x`, for `x` an expression in the environment variable. -/
partial def encodingAtoms (enc x : Expr) (l : Nat) : MetaM (Array Expr) := do
  -- A pair encoding `(e₁.prodMap e₂).trans (Fin.appendEquiv l₁ l₂).toEmbedding` (the pair
  -- instance, `appendWords`) has the atoms of `e₁` at `x.1` followed by those of `e₂` at `x.2`:
  -- evaluating `Fin.append` coordinate by coordinate is slow on wide environments.
  let mut e := enc
  for _ in [0:8] do
    if e.isAppOfArity ``Function.Embedding.trans 5 then break
    if let some e' ← unfoldProjInst? e then e := e'.headBeta; continue
    if e.getAppFn.isConst then
      if let some e' ← unfoldDefinition? e then e := e'.headBeta; continue
    let e' ← whnfR e
    if e' == e then break
    e := e'
  if e.isAppOfArity ``Function.Embedding.trans 5 then
    let f := e.getArg! 3
    let g := e.getArg! 4
    if f.isAppOfArity ``Function.Embedding.prodMap 6 &&
        (g.isAppOfArity ``Equiv.toEmbedding 3) &&
        (g.appArg!.isAppOfArity ``Fin.appendEquiv 3) then
      if let some r ← tryBacktrack? (do
          let e₁ := f.getArg! 4
          let e₂ := f.getArg! 5
          let l₁ ← encodingWidth e₁
          let l₂ ← encodingWidth e₂
          unless l₁ + l₂ == l do return none
          let a₁ ← encodingAtoms e₁ (← whnf (← mkAppM ``Prod.fst #[x])) l₁
          let a₂ ← encodingAtoms e₂ (← whnf (← mkAppM ``Prod.snd #[x])) l₂
          return some (a₁ ++ a₂)) then
        return r
    -- an encoding through a tuple of fields (`word_enc_structure`): the atoms of the tuple's
    -- encoding at the tuple of the fields of `x`
    if !f.isAppOfArity ``Function.Embedding.prodMap 6 then
      if let some r ← tryBacktrack? (do
          let y ← whnf (← mkAppM ``DFunLike.coe #[f, x])
          unless y.isAppOfArity ``Prod.mk 4 do return none
          return some (← encodingAtoms g y l)) then
        return r
  (Array.range l).mapM fun j => do
    whnf (mkApp (← mkAppM ``DFunLike.coe #[enc, x]) (← finLit l j))

/-- Collect local `Basis.Simulates B₀ B` and `Basis.Hom B₀ B` (wrapped via `Basis.Simulates.ofHom`)
witnesses targeting `B`, together with the first witnesses from `Basis.exact` and (when `!standard`)
`Basis.standard`. When only a `Basis.standard` witness `ψ` is present,
`ψ.comp Basis.Simulates.exactStandard` also supplies the `Basis.exact` witness. -/
private def findLocalSims (B : Expr) (standard : Bool) :
    MetaM (Option Expr × Option Expr × Array (Expr × Expr)) := do
  let exactB := mkConst ``Cslib.WordRAM.Basis.exact
  let stdB := mkConst ``Cslib.WordRAM.Basis.standard
  let eqR (a b : Expr) : MetaM Bool := withNewMCtxDepth (withReducible (isDefEq a b))
  let mut exactSim? : Option Expr := none
  let mut standardSim? : Option Expr := none
  let mut sims : Array (Expr × Expr) := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars decl.type)
    let isSim := ty.isAppOfArity ``Cslib.WordRAM.Basis.Simulates 2
    let isHom := ty.isAppOfArity ``Cslib.WordRAM.Basis.Hom 2
    unless isSim || isHom do continue
    let src := ty.getArg! 0
    let tgt := ty.getArg! 1
    unless ← eqR tgt B do continue
    if ← eqR src B then continue
    let φ ← if isSim then pure decl.toExpr
      else mkAppM ``Cslib.WordRAM.Basis.Simulates.ofHom #[decl.toExpr]
    sims := sims.push (src, φ)
    if exactSim?.isNone then
      if ← eqR src exactB then exactSim? := some φ
    if !standard && standardSim?.isNone then
      if ← eqR src stdB then standardSim? := some φ
  if exactSim?.isNone then
    if let some ψ := standardSim? then
      let φ ← mkAppM ``Cslib.WordRAM.Basis.Simulates.comp
        #[ψ, mkConst ``Cslib.WordRAM.Basis.Simulates.exactStandard]
      exactSim? := some φ
      sims := sims.push (exactB, φ)
  return (exactSim?, standardSim?, sims)

/-- Build the initial `(Env, Ctx)` from the entry environment type `δ`, basis `B`, input encoding
`input`, and combinator bundle `comb`. -/
def mkInitialEnvCtx (comb : Combinators) (δ B input : Expr) : MetaM (Env × Ctx) := do
  let k ← encodingWidth input
  let exact ← withNewMCtxDepth (isDefEq B (mkConst ``Cslib.WordRAM.Basis.exact))
  let standard ← withNewMCtxDepth (isDefEq B (mkConst ``Cslib.WordRAM.Basis.standard))
  let (exactSim?, standardSim?, sims) ←
    if exact then pure (none, none, #[]) else findLocalSims B standard
  let atoms ← withLocalDeclD `d δ fun d => do
    (← encodingAtoms input d k).mapM (mkLambdaFVars #[d] ·)
  return ({ ty := δ, k, input, atoms },
    { comb, basis := B, exact, standard, exactSim?, standardSim?, sims })

/-- Locate an expression among the live words: syntactically after `whnf`, as the live words are
themselves in weak-head normal form, and otherwise by definitional equality. -/
def findAtom (atoms : Array Expr) (e : Expr) : MetaM (Option Nat) := do
  let e' ← whnf e
  if let some i := atoms.findIdx? (· == e') then return some i
  -- A projection is first compared with the projections of the same field only, whose bases are
  -- unified under reducible transparency: failed unifications against every word of a wide
  -- environment are what is expensive. Everything else falls back to unification.
  if let .proj s i b := e' then
    for h : j in [0:atoms.size] do
      if let .proj s' i' b' := atoms[j] then
        if s == s' && i == i' then
          if ← withNewMCtxDepth (withReducible (isDefEq b b')) then return some j
  for h : i in [0:atoms.size] do
    if ← withNewMCtxDepth (isDefEq e' atoms[i]) then return some i
  return none

/-- Extract field `idx` when `target` is a full application of constructor `ctorName`. -/
def ctorField? (env : Environment) (ctorName : Name) (idx : Nat)
    (target : Expr) : Option Expr := do
  guard (target.getAppFn.isConstOf ctorName)
  let .ctorInfo ci ← env.find? ctorName | none
  let args := target.getAppArgs
  guard (args.size == ci.numParams + ci.numFields && ci.numParams + idx < args.size)
  some args[ci.numParams + idx]!

/-- Reduce structure projections on constructors and literal `Matrix.vecCons` lookups everywhere. -/
def reduceProjections (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Meta.transform e (post := fun sub => do
    if let .proj s i target := sub then
      if isStructure env s then
        if let some field := ctorField? env (getStructureCtor env s).name i target then
          return .done field
    if let some fnName := sub.getAppFn.constName? then
      if let some info := env.getProjectionFnInfo? fnName then
        if !info.fromClass && sub.getAppNumArgs ≥ info.numParams + 1 then
          let subArgs := sub.getAppArgs
          if let some field := ctorField? env info.ctorName info.i subArgs[info.numParams]! then
            return .done (mkAppN field (subArgs.extract (info.numParams + 1) subArgs.size))
    if let some elem ← reduceVecApp? sub then return .done elem
    return .continue)

/-- Extract the base expression `x` if `fieldExpr` is the `idx`-th projection of structure `s`
from `x`. -/
private def structProjBase? (env : Environment) (s : Name) (ctorName : Name)
    (numParams idx : Nat) (fieldExpr : Expr) : Option Expr :=
  let fieldExpr := fieldExpr.consumeMData
  match fieldExpr with
  | .proj s' i base => if s' == s && i == idx then some base.consumeMData else none
  | _ =>
    if let some fnName := fieldExpr.getAppFn.constName? then
      if let some info := env.getProjectionFnInfo? fnName then
        if !info.fromClass && info.ctorName == ctorName && info.i == idx &&
            fieldExpr.getAppNumArgs == numParams + 1 then
          some fieldExpr.appArg!.consumeMData
        else none
      else none
    else none

/-- Rewrite raw `Expr.proj` nodes into named projection functions and eta-contract
`Ctor.mk params (proj₀ x) … (proj_{m-1} x)` back to `x` in one bottom-up pass so syntactic tactics
such as `omega` see the same projection terms as user hypotheses. -/
def etaContractStructures (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Meta.transform e (post := fun sub => do
    if let .proj s idx base := sub then
      if let some sInfo := getStructureInfo? env s then
        if h : idx < sInfo.fieldNames.size then
          if let some projFn := getProjFnForField? env s sInfo.fieldNames[idx] then
            if let some pInfo := env.getProjectionFnInfo? projFn then
              if !pInfo.fromClass then
                if let some fnApp ← tryBacktrack? (do
                    let fnApp ← mkAppM projFn #[base]
                    if ← withNewMCtxDepth (isDefEq sub fnApp) then return some fnApp
                    return none) then
                  return .done fnApp
    if let some ctorName := sub.getAppFn.constName? then
      if let some (.ctorInfo ci) := env.find? ctorName then
        if isStructure env ci.induct && ci.induct != ``Prod && ci.induct != ``Sigma &&
            ci.numFields > 0 then
          let args := sub.getAppArgs
          if args.size == ci.numParams + ci.numFields then
            if let some base := structProjBase? env ci.induct ctorName ci.numParams 0
                args[ci.numParams]! then
              let allMatch := (List.range ci.numFields).all fun i =>
                structProjBase? env ci.induct ctorName ci.numParams i
                  args[ci.numParams + i]! == some base
              if allMatch then
                if ← withNewMCtxDepth (isDefEq sub base) then
                  return .done base
    return .continue)

/-- `φ₀ ∧ (φ₁ ∧ … φₙ)`, or `True`. -/
def conj : List Expr → Expr
  | [] => mkConst ``True
  | [f] => f
  | f :: fs => mkAnd f (conj fs)

/-- Project the conjunct at `pos` out of a proof of `conj` of `size` facts. -/
def conjunct (h : Expr) (size pos : Nat) : MetaM Expr := do
  let mut h := h
  for _ in [0:pos] do h ← mkAppM ``And.right #[h]
  if pos + 1 == size then return h
  mkAppM ``And.left #[h]

/-- `![x₀, …, xₙ]` over element type `elemTy` (default `ℕ`). -/
def vecOf (xs : List Expr) (elemTy : Expr := mkConst ``Nat) : MetaM Expr := do
  match xs with
  | [] => mkAppOptM ``Matrix.vecEmpty #[elemTy]
  | x :: xs => mkAppM ``Matrix.vecCons #[x, ← vecOf xs elemTy]

/-- Extract `a` from `pure a` in `Pure.pure`, `PFunctor.FreeM.pure`, or a projected `Pure` call. -/
def pureArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Pure.pure 4 || e.isAppOfArity ``PFunctor.FreeM.pure 3 ||
      (e.getAppFn matches .proj ``Pure 0 _ && e.getAppNumArgs == 2) then
    some e.appArg!
  else none

/-- Extract `(β, x, k)` from `x >>= k` in `Bind.bind`, `PFunctor.FreeM.bind`, or a projected
`Bind` call. -/
def bindArgs? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``Bind.bind 6 then
    some (e.getArg! 2, e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``PFunctor.FreeM.bind 5 then
    some (e.getArg! 1, e.getArg! 3, e.getArg! 4)
  else if e.getAppFn matches .proj ``Bind 0 _ && e.getAppNumArgs == 4 then
    some (e.getArg! 0, e.getArg! 2, e.getArg! 3)
  else none

/-- `fun _ _ => 0` over state type `stateTy` (default `Memory.State`). -/
def zeroWork (δ : Expr) (stateTy : Expr := mkConst ``Memory.State) : MetaM Expr :=
  withLocalDeclD `d δ fun d => withLocalDeclD `s stateTy fun s =>
    mkLambdaFVars #[d, s] (mkNatLit 0)

/-- Whether a grading is definitionally zero over `stateTy` (default `Memory.State`), without
assigning its metavariables. -/
def isZeroWork (δ work : Expr) (stateTy : Expr := mkConst ``Memory.State) : MetaM Bool := do
  withNewMCtxDepth <| withReducible <| isDefEq work (← zeroWork δ stateTy)

/-- The local-work grading of a completed certificate. -/
def certificateWork (comb : Combinators) (proof : Expr) : MetaM Expr := do
  let ty ← inferType proof
  unless ty.isAppOfArity comb.cert 10 do
    throwError "realize: internal error reading a certificate's work"
  return ty.getArg! 9

/-- Absorb fixed finite composition control while retaining the component grades. -/
def absorbControl (comb : Combinators) (proof work : Expr) (factor : Nat) :
    TermElabM Expr := do
  let ty ← inferType proof
  let target := mkAppN ty.getAppFn (ty.getAppArgs.set! 9 work)
  let result ← mkFreshExprMVar target
  let args := ty.getAppArgs
  let transfer ← mkAppOptM comb.monoMul
    #[args[4]!, args[2]!, args[3]!, args[0]!, args[1]!, args[5]!, args[6]!, args[7]!,
      args[8]!, args[9]!, work, proof, mkNatLit factor]
  let [bound] ← result.mvarId!.apply transfer
    | throwError "realize: internal error absorbing finite control"
  let h ← Term.withSynthesize <| Term.elabTermEnsuringType
    (← `(by intro d s; omega)) (some (← bound.getType))
  bound.assign h
  instantiateMVars result

/-- `fun _ _ _ => True`. -/
def trueSafe (δ : Expr) : MetaM Expr :=
  withLocalDeclD `w (mkConst ``Nat) fun w => withLocalDeclD `d δ fun d =>
    withLocalDeclD `s (mkConst ``Memory.State) fun s => mkLambdaFVars #[w, d, s] (mkConst ``True)

/-- The input encoding of the continuation of a bind. -/
private def appendInput (env : Env) (answer : Expr) (l : Nat) : MetaM Expr := do
  let prod ← mkAppM ``Function.Embedding.prodMap #[env.input, answer]
  let app ← mkAppM ``Equiv.toEmbedding
    #[← mkAppOptM ``Fin.appendEquiv #[mkConst ``Nat, mkNatLit env.k, mkNatLit l]]
  mkAppM ``Function.Embedding.trans #[prod, app]

/-- The environment of the continuation of a bind whose answer has type `α`. When `idNat` is true,
`answer` is the canonical 1-word `ℕ` encoding and existing atoms are reused directly. -/
def extend (env : Env) (α answer : Expr) (l : Nat) (idNat : Bool := false) :
    MetaM Env := do
  let ty ← mkAppM ``Prod #[env.ty, α]
  let input ← appendInput env answer l
  let atoms ← withLocalDeclD `x ty fun x => do
    let x1 ← mkAppM ``Prod.fst #[x]
    let x2 ← mkAppM ``Prod.snd #[x]
    let old ← if idNat then pure (env.atoms.map (·.beta #[x1]))
      else env.atoms.mapM fun a => whnf (a.beta #[x1])
    let new ← if idNat then pure #[x2] else encodingAtoms answer x2 l
    (old ++ new).mapM (mkLambdaFVars #[x] ·)
  return { ty, k := env.k + l, input, atoms }

/-- The reply and next memory of a client from memory `s`, in the client's terms. -/
def replyState (m s : Expr) : MetaM (Expr × Expr) := do
  let m' ← whnfR m
  if let some a := pureArg? m' then return (a, s)
  if m'.isAppOfArity ``PFunctor.FreeM.lift 2 then
    let op ← whnfR m'.appArg!
    let mem ← mkAppM ``Memory.State.mem #[s]
    let frontier ← mkAppM ``Memory.State.frontier #[s]
    if let some a := op.app1? ``Memory.Op.read then return (mkApp mem a, s)
    if let some (a, v) := op.app2? ``Memory.Op.write then
      return (mkConst ``Unit.unit,
        ← mkAppM ``Memory.State.mk #[← mkAppM ``Function.update #[mem, a, v], frontier])
    if let some n := op.app1? ``Memory.Op.alloc then
      return (frontier, ← mkAppM ``Memory.State.mk
        #[← mkAppM ``Cslib.WordRAM.clear #[mem, frontier, n], ← mkAppM ``HAdd.hAdd #[frontier, n]])
    if let some n := op.app1? ``Memory.Op.allocDirty then
      return (frontier, ← mkAppM ``Memory.State.mk #[mem, ← mkAppM ``HAdd.hAdd #[frontier, n]])
  let spec ← mkAppM ``Memory.spec #[mkNatLit 0]
  return (← mkAppM ``StateTransitionSpec.clientResult #[spec, s, m],
    ← mkAppM ``StateTransitionSpec.clientState #[spec, s, m])

/-- The result type of a memory client. -/
def resultType (body : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType body)
  unless ty.isAppOfArity ``PFunctor.FreeM 2 do
    throwError "realize: expected a memory client, got{indentExpr body}\nof type{indentExpr ty}"
  whnf ty.appArg!

/-- The encoding of an intermediate answer type. -/
def encodingOf (α : Expr) : MetaM Expr := do
  let some inst ← synthInstance? (← mkAppM ``WordEncoding #[α])
    | throwError "realize: no `WordEncoding` instance for the answer type{indentExpr α}"
  let e ← mkAppOptM ``WordEncoding.encode #[α, inst]
  return (← unfoldProjInst? e).getD e

/-- `pure a` in deterministic client monad `prog` (default `Memory.Prog`), for an answer of any
type. -/
def detPure (a : Expr) (prog : Expr := mkConst ``Memory.Prog) : MetaM Expr := do
  mkAppOptM ``Pure.pure #[prog, none, ← inferType a, a]

/-- `Bind.bind (pure a) cont` in deterministic client monad `prog` (default `Memory.Prog`), for an
answer of any type. -/
def bindPure (a cont : Expr) (prog : Expr := mkConst ``Memory.Prog) : MetaM Expr := do
  mkAppOptM ``Bind.bind #[prog, none, none, none, ← detPure a prog, cont]

/-- A proof of `lhs = rhs`, for `lhs` of the form `pure a >>= f` and `rhs` its reduct `f a`, by
`pure_bind`. Unlike `rfl`, it does not let the kernel compare a staged call `pure a >>= f` with
the call `f a` by unfolding the callee, whose definitional height is unbounded (R15). Falls back
to `rfl` when the monad has no `LawfulMonad` instance. -/
def pureBindEq (lhs rhs : Expr) : MetaM Expr := do
  let fallback : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs rhs)
  let c ← mkConstWithFreshMVarLevels ``pure_bind
  let (xs, _, ty) ← forallMetaTelescope (← inferType c)
  let some (_, l, _) := ty.eq? | return ← fallback
  -- the monad and its instances first, then the left side only: the right side `?f ?x` is then
  -- `f a`, not a higher-order unification problem
  let lhsTy ← whnfR (← inferType lhs)
  unless lhsTy.isApp && (← isDefEq xs[0]! lhsTy.appFn!) do return ← fallback
  for x in xs do
    if !(← x.mvarId!.isAssigned) then
      let xTy ← instantiateMVars (← inferType x)
      if (← isClass? xTy).isSome then
        let some inst ← synthInstance? xTy | return ← fallback
        x.mvarId!.assign inst
  unless ← isDefEq l lhs do return ← fallback
  mkExpectedTypeHint (← instantiateMVars (mkAppN c xs)) (← mkEq lhs rhs)

/-- Restate a certificate for the staged client `fun d => pure v >>= f d` for the client
`fun d => f d v`, by `pure_bind` (`congr` is the judgment's congruence rule, and `progIdx` is the
program argument slot in the certificate, default `5`). A certificate whose client is not of this
form is returned unchanged. -/
def contractStaged (congr : Name) (proof : Expr) (progIdx : Nat := 5) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType proof)
  let p := ty.getArg! progIdx
  let .forallE _ δ _ _ ← whnf (← inferType p) | return proof
  withLocalDeclD `d δ fun d => do
    let lhs ← Core.betaReduce (p.beta #[d])
    let some (_, m, f) := bindArgs? lhs | return proof
    let some a := pureArg? m | return proof
    let rhs ← Core.betaReduce (f.beta #[a])
    let eq ← mkLambdaFVars #[d] (← pureBindEq lhs rhs)
    mkAppM congr #[proof, eq]

/-- A loop environment `D` some of whose encoded words are not live, together with
`pure D >>= fun e => loop e`, which computes it once before the loop. `none` when every word of
`D` is live or `D` has no word encoding. -/
def stageLoopEnv? (atoms : Array Expr) (D : Expr)
    (loop : Expr → MetaM Expr) : MetaM (Option Expr) := do
  let Δ ← inferType D
  let some inst ← synthInstance? (← mkAppM ``WordEncoding #[Δ]) | return none
  let enc ← mkAppOptM ``WordEncoding.encode #[Δ, inst]
  let enc := (← unfoldProjInst? enc).getD enc
  let k ← encodingWidth enc
  let coords ← encodingAtoms enc D k
  if ← coords.allM fun c => do return (← findAtom atoms c).isSome then return none
  let cont ← withLocalDeclD `e Δ fun e => do mkLambdaFVars #[e] (← loop e)
  return some (← bindPure D cont)

/-- Prove `∀ d i, output (f d) i = g i (input d)` for `i : Fin l` by `Fin.cases`, with one `rfl` per
coordinate. Both sides are the same coordinate by construction of `g` (`coordinates`, `analyze`);
the kernel checks each `rfl`. -/
def proveResult (ty : Expr) (l : Nat) : MetaM Expr :=
  forallBoundedTelescope ty (some 2) fun xs eq => do
    let #[d, i] := xs | throwError "realize: internal error in the result encoding"
    let P ← mkLambdaFVars #[i] eq
    let rec cover (n : Nat) (emb : Expr → MetaM Expr) : MetaM Expr := do
      let finN := mkApp (mkConst ``Fin) (mkNatLit n)
      match n with
      | 0 => withLocalDeclD `j finN fun j => do
        mkLambdaFVars #[j] (← mkAppOptM ``Fin.elim0 #[P.beta #[← emb j], j])
      | m + 1 => do
        let motive ← withLocalDeclD `j finN fun j => do mkLambdaFVars #[j] (P.beta #[← emb j])
        let goal := P.beta #[← emb (← mkNumeral finN 0)]
        let some (_, lhs, _) := goal.eq?
          | throwError "realize: internal error in the result encoding"
        let h0 ← mkExpectedTypeHint (← mkEqRefl lhs) goal
        let hs ← cover m fun j => do emb (← mkAppM ``Fin.succ #[j])
        mkAppOptM ``Fin.cases #[mkNatLit m, motive, h0, hs]
    mkLambdaFVars #[d] (← cover l pure)

/-- Check a certificate's output encoding against the required one. -/
def checkOutput (comb : Combinators) (proof : Expr) (output? : Option Expr) :
    MetaM Expr := do
  let ty ← instantiateMVars (← inferType proof)
  unless ty.isAppOfArity comb.cert 10 do
    throwError "realize: internal error, not a certificate"
  let out := ty.getArg! 7
  if let some o := output? then
    unless ← isDefEq out o do
      throwError "realize: the query returns its answer encoded by{indentExpr out}\n\
        but the goal requires{indentExpr o}"
  return out

/-- Apply `funext` across `xs` in outer-to-inner order around a pointwise equality proof `eq`. -/
def mkFunextN (xs : Array Expr) (eq : Expr) : MetaM Expr :=
  xs.foldrM (init := eq) fun x acc => do mkAppM ``funext #[← mkLambdaFVars #[x] acc]

/-- Transport a certificate's domain or work along an equality of its functions. -/
def transportField (proof eq : Expr) (index : Nat) : MetaM Expr := do
  let ty ← inferType proof
  let wrap ← withLocalDeclD `field (← inferType (ty.getArg! index)) fun field =>
    mkLambdaFVars #[field] (mkAppN ty.getAppFn (ty.getAppArgs.set! index field))
  mkAppM ``Eq.mp #[← mkAppM ``congrArg #[wrap, eq], proof]

/-- State `proof` as `comb.cert B prog input output safe work`, for the client `prog`
as written and the domain `safe` in the client's terms.

The rule's statement agrees with this one by construction: up to unfolding `prog`, reducing
structure projections, and evaluating the live words, which were located as the weak-head normal
forms of `input d i`. The kernel checks the agreement locally at each form. Elaboration does not
re-check it, because unfolding composed domains with nested interpreter runs grows with the
client. -/
def certify (ctx : Ctx) (env : Env) (proof prog output safe work : Expr) : MetaM Expr := do
  mkExpectedTypeHint proof
    (← mkAppM ctx.comb.cert #[ctx.basis, prog, env.input, output, safe, work])

/-- Apply a zero-work `bind₀_of_run` rule at closed-form `reply` and `next` functions using
pointwise `rfl` agreement proofs. -/
def bindZeroRun (rule : Name) (hP hQ reply next : Expr) : MetaM Expr := do
  let refl (f : Expr) : MetaM Expr :=
    lambdaBoundedTelescope f 2 fun xs b => do mkLambdaFVars xs (← mkEqRefl b)
  mkAppM rule #[hP, hQ, reply, next, ← refl reply, ← refl next]

/-- Compose at a closed-form reply and next memory, retaining component work while absorbing
the bind's fixed control. The zero-work case keeps `bind₀_of_run`. -/
def bindRun (comb : Combinators) (hP hQ reply next : Expr) : TermElabM Expr := do
  let pTy ← inferType hP
  let workP := pTy.getArg! 9
  let workQ ← certificateWork comb hQ
  let pZero ← isZeroWork (pTy.getArg! 2) workP
  let qZero ← isZeroWork ((← inferType hQ).getArg! 2) workQ
  if !pZero || !qZero then
    let (work, charged) ← withLocalDeclD `d (pTy.getArg! 2) fun d =>
      withLocalDeclD `s (mkConst ``Memory.State) fun s => do
        let pair ← mkAppM ``Prod.mk #[d, reply.beta #[d, s]]
        let wp := workP.beta #[d, s]
        let wq := workQ.beta #[pair, next.beta #[d, s]]
        let sum ← if pZero then pure wq else if qZero then pure wp
          else mkAppM ``HAdd.hAdd #[wp, wq]
        let charged ← mkAppM ``HAdd.hAdd
          #[← mkAppM ``HAdd.hAdd #[wp, wq], mkNatLit 1]
        return (← mkLambdaFVars #[d, s] (← reduceProjections sum),
          ← mkLambdaFVars #[d, s] (← reduceProjections charged))
    let proof ← mkAppM comb.bind #[hP, hQ]
    let ty ← inferType proof
    let proof ← mkExpectedTypeHint proof (mkAppN ty.getAppFn (ty.getAppArgs.set! 9 charged))
    return ← absorbControl comb proof work 1
  bindZeroRun comb.bind0OfRun hP hQ reply next

/-- Compose a staged pure value `val` (leaving memory unchanged) with continuation `hCont`. -/
def bindPureProof (comb : Combinators) (d val hVal hCont : Expr) : TermElabM Expr := do
  let (reply, next) ← withLocalDeclD `s (mkConst ``Memory.State) fun s => do
    return (← mkLambdaFVars #[d, s] val, ← mkLambdaFVars #[d, s] s)
  bindRun comb hVal hCont reply next

/-- Compose a staged pure `Out` (`hVal`) at value `val` with continuation `Out` (`hCont`). -/
def bindPureOut (comb : Combinators) (d val : Expr) (hVal hCont : Out) :
    TermElabM Out := do
  let proof ← bindPureProof comb d val hVal.proof hCont.proof
  let safe ← withLocalDeclD `w (mkConst ``Nat) fun w =>
    withLocalDeclD `s (mkConst ``Memory.State) fun s => do
      let pair ← mkAppM ``Prod.mk #[d, val]
      mkLambdaFVars #[w, d, s] (mkAnd (hVal.safe.beta #[w, d, s])
        (← reduceProjections (hCont.safe.beta #[w, pair, s])))
  let proof ← contractStaged comb.congr proof
  return { proof, output := hCont.output, safe, work := ← certificateWork comb proof }

/-- Contract `(p.1, p.2)` to `p`, innermost first, so that a tuple of projections of one value is
stated as that value. -/
private def etaContractProd (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun sub => do
    if sub.isAppOfArity ``Prod.mk 4 then
      let a := (sub.getArg! 2).consumeMData
      let b := (sub.getArg! 3).consumeMData
      let base? (x : Expr) (fn : Name) (idx : Nat) : Option Expr :=
        if x.isAppOfArity fn 3 then some x.appArg!.consumeMData
        else if let .proj ``Prod i p := x then (if i == idx then some p.consumeMData else none)
        else none
      if let (some p, some q) := (base? a ``Prod.fst 0, base? b ``Prod.snd 1) then
        if p == q then return .done p
    return .continue)

/-- State a loop body's grade or domain `F (e₀, x.2)` for the client's loop environment `(Δ × σ)`:
the client's environment `D` (the value of the loop environment at `e₀`) becomes `x.1`, so that
the result agrees with `F (e₀, ·)` at `(D, ·)` definitionally and is stated as the client's own
predicate on its loop's pairs whenever the body's is. -/
private def abstractLoopEnv (x D e : Expr) : MetaM Expr := do
  unless ← realizeOption realize.clientLoopDomains do return ← reduceProjections e
  let e ← etaContractProd (← reduceProjections e)
  let x1 ← mkAppM ``Prod.fst #[x]
  let D ← etaContractProd (← reduceProjections D)
  let e ← if D.hasLooseBVars then pure e else
    pure ((← kabstract e D).instantiate1 x1)
  etaContractProd (← reduceProjections e)

/-- State a loop body's domain in the client's loop environment `(Δ × σ)` at fixed `e₀`, where the
client's loop environment is `D`. -/
def adaptLoopSafe (pairTy e₀ D bodySafe : Expr) : MetaM Expr :=
  withLocalDeclD `w (mkConst ``Nat) fun w =>
    withLocalDeclD `x pairTy fun x =>
      withLocalDeclD `s (mkConst ``Memory.State) fun s => do
        let y ← mkAppM ``Prod.mk #[e₀, ← mkAppM ``Prod.snd #[x]]
        let b ← abstractLoopEnv x D (bodySafe.beta #[w, y, s])
        let f ← mkLambdaFVars #[w, x, s] b
        return if ← realizeOption realize.clientLoopDomains then f.eta else f

/-- State a loop body's local work in the client's loop environment `(Δ × σ)` at fixed `e₀`,
with the pointwise `rfl` agreement proof `∀ x s, bodyWork (e₀, x) s = clientWork (D, x) s`. -/
def adaptLoopWork (pairTy σ e₀ D bodyWork : Expr) : MetaM (Expr × Expr) := do
  let state := mkConst ``Memory.State
  let clientWork ← withLocalDeclD `x pairTy fun x =>
    withLocalDeclD `s state fun s => do
      let y ← mkAppM ``Prod.mk #[e₀, ← mkAppM ``Prod.snd #[x]]
      let b ← abstractLoopEnv x D (bodyWork.beta #[y, s])
      let f ← mkLambdaFVars #[x, s] b
      return if ← realizeOption realize.clientLoopDomains then f.eta else f
  let hw ← withLocalDeclD `x σ fun x => withLocalDeclD `s state fun s => do
    let lhs := bodyWork.beta #[← mkAppM ``Prod.mk #[e₀, x], s]
    let rhs := clientWork.beta #[← mkAppM ``Prod.mk #[D, x], s]
    mkLambdaFVars #[x, s] (← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs rhs))
  return (clientWork, hw)

/-- Express a continuation over the entry environment paired with the first client's answer. -/
def bindContinuation (env : Env) (d f α encoding : Expr) : MetaM (Env × Expr) := do
  let l ← encodingWidth encoding
  let env' ← extend env α encoding l
  let fd ← mkLambdaFVars #[d] f
  let q ← withLocalDeclD `x env'.ty fun x => do
    let x1 ← mkAppM ``Prod.fst #[x]
    let x2 ← mkAppM ``Prod.snd #[x]
    mkLambdaFVars #[x] (fd.beta #[x1, x2]).headBeta
  return (env', q)

end Cslib.Tactic.Realize

end
