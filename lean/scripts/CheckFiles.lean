/-
Check that each Lean file elaborates with no error, as `lean FILE` does, in
one process: the files with the same imports share one import of the library,
which takes most of the time of a small file.

Run: lake env lean --run scripts/CheckFiles.lean FILE…

It prints `ok FILE` or `FAIL FILE` for each file, and the errors of the file
after `FAIL`. It fails if a file has an error. No file sees the declarations,
the notations or the options of another one: each starts from the environment
of its imports, which does not change.
-/
import Lean

open Lean Elab

/-- The errors of a file, and the environments of the imports seen until now. -/
unsafe def checkFile (path : String) (envs : List (Array Import × Environment)) :
    IO (List String × List (Array Import × Environment)) := do
  let input := Parser.mkInputContext (← IO.FS.readFile path) path
  let (header, state, messages) ← Parser.parseHeader input
  let imports := headerToImports header
  let (env, envs) ← match envs.find? (toString ·.1 == toString imports) with
    | some (_, env) => pure (env, envs)
    | none => do
      -- An import with the extensions needs this, each time.
      enableInitializersExecution
      let env ← importModules imports {} (trustLevel := 1024) (loadExts := true)
      pure (env, (imports, env) :: envs)
  let done ← IO.processCommands input state (Command.mkState env messages {})
  let errors := done.commandState.messages.toList.filter (·.severity == .error)
  return (← errors.mapM (·.toString), envs)

unsafe def main (files : List String) : IO UInt32 := do
  if files.isEmpty then
    IO.eprintln "no files to check"
    return 1
  initSearchPath (← findSysroot)
  let mut envs := []
  let mut bad := false
  for f in files do
    let errors ← try
        let (errors, envs') ← checkFile f envs
        envs := envs'
        pure errors
      catch e => pure [s!"{f}: {e}"]
    if errors.isEmpty then
      IO.println s!"ok {f}"
    else
      bad := true
      IO.println s!"FAIL {f}"
      for e in errors do IO.println e
  return if bad then 1 else 0
