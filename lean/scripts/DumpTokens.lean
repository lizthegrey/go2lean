import Lean
open Lean Parser

/-- Prints every token of the Lean parser in the environment of the modules
named on the command line (default: Go2Lean), one per line. The translator
escapes each Go name that is one of these tokens that reads like an
identifier (internal/translate/leantokens.go).

It also prints the words that start a term or a `do` element and are not
tokens (`assert`, `erased`): Lean reads `← assert n` as the syntax of
`assert`, and not as a call of a function with that name (issue #1529). -/
unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← Lean.findSysroot)
  let mods := if args.isEmpty then ["Go2Lean"] else args
  let env ← importModules (mods.toArray.map fun m => ({module := m.toName} : Import)) {} (loadExts := true)
  let mut words := (getTokenTable env).findPrefix ""
  let kinds := [identKind, nameLitKind, numLitKind, strLitKind, scientificLitKind, charLitKind, hexnumKind]
  for c in [`term, `doElem] do
    let some cat := (parserExtension.getState env).categories.find? c
      | throw (IO.userError s!"no parser category {c}")
    for table in [cat.tables.leadingTable, cat.tables.trailingTable] do
      for (k, _) in table do
        let s := k.toString (escape := false)
        unless kinds.contains k || words.contains s do words := words.push s
  for s in words.qsort (· < ·) do
    IO.println s
