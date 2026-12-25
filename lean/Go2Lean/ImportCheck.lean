/-
The check of a generated file that imports Lean modules of the user
(`//lean:import`).

An import can change what the text of the model means: an instance, a
coercion, a notation or a name of the imported module can take the place of
the one that go2lean means. So Lean elaborates the text a second time without
the imports, and the model must be the same. Only the `//lean:def`
definitions can use the imported modules.
-/
import Lean

open Lean Elab Command Meta

namespace Go2Lean.ImportCheck

/-- Remove `mdata`, which has no meaning. -/
partial def strip (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ e => some (strip e)
    | _ => none

/-- Do `a` and `b` mean the same? Two elaborations can find an instance on two
paths, so the terms can differ where an instance unfolds to the other. The
kernel checks what `isDefEq` accepts. -/
def same (a b : Expr) : MetaM Bool := do
  if strip a == strip b then return true
  unless ← withTransparency .instances (isDefEq a b) do return false
  ofExceptKernelException (Kernel.isDefEq (← getEnv) {} a b)

private unsafe def initializersUnsafe : BaseIO Unit := enableInitializersExecution

/-- Permit `processHeader` to run the initializers of the modules that it
imports, which are those that this file has already run. -/
@[implemented_by initializersUnsafe] private opaque permitInitializers : BaseIO Unit

/-- Elaborate `text` as a file, and give its environment. -/
def elabText (text : String) (opts : Options) : CommandElabM Environment := do
  let input := Parser.mkInputContext text (← getFileName)
  let (header, parser, msgs) ← Parser.parseHeader input
  permitInitializers
  let (env, msgs) ← processHeader header opts msgs input
  -- `processCommands` does not keep the messages of the header.
  for m in msgs.toList do
    if m.severity matches .error then throwError "go_check_imports: {m.data}"
  let s ← IO.processCommands input parser (Command.mkState env {} opts)
  for m in s.commandState.messages.toList do
    if m.severity matches .error then
      throwError "the model does not build without the modules of //lean:import, so it uses more of \
        them than the //lean:def definitions do: {m.data}"
  return s.commandState.env

/-- The text of the file before `stop`, with no import of `modules`, and with
the declaration `opaques[i]` in place of the definition `defs[i]`. It is opaque,
and not an axiom, so that Lean can compile a loop whose measure uses it. -/
def referenceText (modules : Array String) (defs : Array Name) (opaques : Array String)
    (stop : String.Pos.Raw) : CommandElabM String := do
  let map ← getFileMap
  let mut cuts : Array (Nat × Nat × String) := #[]
  for d in defs, a in opaques do
    let some r ← findDeclarationRanges? d | throwError "go_check_imports: no definition {d}"
    cuts := cuts.push ((map.ofPosition r.range.pos).byteIdx, (map.ofPosition r.range.endPos).byteIdx, a)
  let mut out := ""
  let mut at_ := 0
  for (b, e, a) in cuts.qsort (·.1 < ·.1) do
    unless at_ ≤ b do throwError "go_check_imports: the definitions overlap"
    out := out ++ String.Pos.Raw.extract map.source ⟨at_⟩ ⟨b⟩ ++ a
    at_ := e
  out := out ++ String.Pos.Raw.extract map.source ⟨at_⟩ stop
  let lines := out.splitOn "\n"
  for m in modules do
    unless lines.contains s!"import {m}" do throwError "go_check_imports: no line `import {m}`"
  return "\n".intercalate (lines.filter fun l => !modules.any (l == s!"import {·}"))

/-- Compare each constant that the file makes with the one of `ref`. -/
def compare (ref : Environment) (defs : Array Name) : MetaM Unit := do
  let env ← getEnv
  let own (env : Environment) : Array (Name × ConstantInfo) :=
    env.constants.foldStage2 (fun a n c => a.push (n, c)) #[]
  let isDef (n : Name) : Bool := defs.any (·.isPrefixOf (privateToUserName n))
  -- Lean makes these only when a tactic needs them: equations, which are theorems, and the
  -- splitter of a `match`. The name alone does not tell: a Go function can be `_F`.
  let onDemand (n : Name) (r : ConstantInfo) : Bool :=
    r matches .thmInfo _ ||
      match n with
      | .str m "splitter" => (Match.Extension.getMatcherInfo? ref (privateToUserName m)).isSome
      | _ => false
  let differs (n : Name) : MetaM Unit :=
    throwError "{n} is not the same without the modules of //lean:import: a module can change only \
      what the //lean:def definitions mean, not the model of the Go code or a contract. An instance, \
      a coercion, a notation or a name of the module takes the place of the one that go2lean means: \
      make it `scoped` or `local`, or rename it."
  for (n, r) in own ref do
    if isDef n then continue
    let some c := env.find? n
      | if onDemand n r then continue else differs n
    unless c.levelParams.length == r.levelParams.length do differs n
    -- The names of universes mean nothing, and those that Lean makes up have the name of the file.
    let inC (e : Expr) : Expr := e.instantiateLevelParams r.levelParams (c.levelParams.map .param)
    unless ← same c.type (inC r.type) do differs n
    match c, r with
    -- A theorem has the same meaning with each proof.
    | .thmInfo _, .thmInfo _ => pure ()
    | .inductInfo a, .inductInfo b =>
      unless a.ctors == b.ctors && a.numParams == b.numParams do differs n
    | .defnInfo a, .defnInfo b => unless ← same a.value (inC b.value) do differs n
    | .opaqueInfo a, .opaqueInfo b => unless ← same a.value (inC b.value) do differs n
    | .axiomInfo _, .axiomInfo _ | .ctorInfo _, .ctorInfo _ | .recInfo _, .recInfo _
    | .quotInfo _, .quotInfo _ => pure ()
    | _, _ => differs n
  -- Each contract and trusted axiom of the file is in the text.
  for (n, c) in own env do
    if !isDef n && !ref.contains n && (c matches .axiomInfo _ || (n.isStr && n.getString! == "spec")) then
      differs n

end Go2Lean.ImportCheck

/-- `go_check_imports [M, …] | F (x : T) : R | …` is the last command of a
generated file with `//lean:import M`. It elaborates the file again with no
import of `M` and with an unknown value in place of each `//lean:def`
definition `F`, and fails if a declaration of the file is not the same. -/
syntax (name := goCheckImports) "go_check_imports" "[" ident,* "]" (ppLine "| " declId ppIndent(declSig))* : command

@[command_elab goCheckImports] def elabGoCheckImports : CommandElab := fun stx => do
  let some start := stx.getPos? | throwUnsupportedSyntax
  let src := (← getFileMap).source
  let textOf (first last : Syntax) : CommandElabM String := do
    let (some a, some b) := (first.getPos?, last.getTailPos?) | throwUnsupportedSyntax
    return String.Pos.Raw.extract src a b
  let modules ← stx[2].getSepArgs.mapM fun m => textOf m m
  let ns ← getCurrNamespace
  let defs := stx[4].getArgs.map fun d => ns ++ d[1][0].getId
  let opaques ← stx[4].getArgs.mapM fun d => return "opaque " ++ (← textOf d[1] d[2])
  let ref ← Go2Lean.ImportCheck.elabText (← Go2Lean.ImportCheck.referenceText modules defs opaques start) (← getOptions)
  liftTermElabM (Go2Lean.ImportCheck.compare ref defs)
