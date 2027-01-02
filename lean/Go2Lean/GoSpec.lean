/-
The `go_spec` command.

The generated file states the contract of a Go function `F` as a definition,
`F.spec`. The proof file proves `theorem F.correct : F.spec`. `vcgen` cannot use
`F.correct` as a spec directly, because its type is the name `F.spec`, not a
Hoare triple. `go_spec F.correct` adds a copy `F.correct.triple` with the
unfolded type, and gives it the `spec` attribute. Then a proof of a function
that calls `F` uses the contract of `F`.
-/
import Lean
import Std.WP

open Lean Elab Command Meta

/-- The form of the contract of a function in `HeapM` at a call (issue #90).
Its contract is `∀ args h0, ⦃ fun h => h = h0 ∧ P h ⦄ F args ⦃ Q h0 ⦄`: `h0`
is the heap at the call. At a call, `vcgen` needs `Heap.triple_call_named`
of it: the caller proves `P` of the heap now, and its rest from the
postcondition of the call, which is marked with the name of the function
(`Heap.Post`), so that `go_mem` names the hypothesis. It gives the value
and the type of the theorem, or none if the contract does not have the form
of `HeapM`. -/
def heapCallSpec? (n : Name) (lvls : List Level) (ty : Expr) : MetaM (Option (Expr × Expr)) :=
  forallTelescope ty fun xs body => do
    if xs.isEmpty then return none
    -- A cheap test first: the triple is of `HeapM`. The unification of
    -- `mkAppM` below can be slow on a big contract of another monad.
    if (body.find? (·.isConstOf `Go2Lean.HeapM)).isNone then return none
    let h0 := xs.back!
    let hx ← mkLambdaFVars #[h0] (mkAppN (mkConst n lvls) xs)
    let last (m : Name) : String := match m with
      | .str _ s => s
      | _ => ""
    let base := if last n == "correct" then n.getPrefix else n
    let fname := last base
    try
      let v ← mkAppM `Go2Lean.Heap.triple_call_named #[toExpr fname, hx]
      let v ← instantiateMVars v
      if v.hasExprMVar then return none
      let v ← mkLambdaFVars xs.pop v
      let t ← instantiateMVars (← inferType v)
      let t ← Core.betaReduce t
      return some (v, t)
    catch _ => return none

/-- The form of the contract of a function with `//lean:on_panic C` at a call:
`GoM.triple_onPanic` of it, or `GoIO.triple_onPanic`. The caller goes on with the result, or with the
panic and `C`. It gives the value and the type of the theorem, or none if the
contract does not have an error postcondition of `//lean:on_panic`. -/
def onPanicCallSpec? (n : Name) (lvls : List Level) (ty : Expr) : MetaM (Option (Expr × Expr)) :=
  forallTelescope ty fun xs body => do
    let args := body.getAppArgs
    unless body.isAppOf `Std.WP.Triple && args.size > 0 &&
      args.back!.isAppOfArity `Go2Lean.GoError.onPanic 1 do return none
    let h := mkAppN (mkConst n lvls) xs
    let v ← try mkAppM `Go2Lean.GoM.triple_onPanic #[h]
      catch _ => mkAppM `Go2Lean.GoIO.triple_onPanic #[h]
    let v ← mkLambdaFVars xs (← instantiateMVars v)
    let t ← Core.betaReduce (← instantiateMVars (← inferType v))
    return some (v, t)

/-- Register a proved contract as a `vcgen` spec. For a function in `HeapM`
(issue #90), and for one with `//lean:on_panic`, the spec is `F.correct.call`,
the form at a call (`heapCallSpec?`, `onPanicCallSpec?`). -/
elab "go_spec " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo n
  let ty ← liftTermElabM <| whnfR ci.type
  let lvls := ci.levelParams.map mkLevelParam
  let call ← liftTermElabM do
    if let some s ← heapCallSpec? n lvls ty then return some s
    onPanicCallSpec? n lvls ty
  if let some (v, t) := call then
    let cn := n ++ `call
    liftCoreM <| addDecl <| .thmDecl {
      name := cn
      levelParams := ci.levelParams
      type := t
      value := v }
    elabCommand (← `(attribute [spec] $(mkIdent cn)))
    return
  let tn := n ++ `triple
  liftCoreM <| addDecl <| .thmDecl {
    name := tn
    levelParams := ci.levelParams
    type := ty
    value := mkConst n lvls }
  elabCommand (← `(attribute [spec] $(mkIdent tn)))
