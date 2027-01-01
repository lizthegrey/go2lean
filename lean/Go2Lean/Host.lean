/-
Models of more calls that read or change the host: the results of a pattern of
file names, the search for a program, the stack of the goroutine, and the
description of the machine (#1475). They continue `Os.lean`.

| Go | Model |
|---|---|
| `filepath.Glob(pattern)` | `Std.filepathGlob` |
| `exec.LookPath(file)` | `Std.execLookPath` |
| `runtime.FuncForPC(pc)`, `f.Name()`, `f.FileLine(pc)` | `Std.runtimeFuncForPC`, `runtimeFuncName`, `runtimeFuncFileLine` |
| `runtime.Callers(skip, pc)` | `Std.runtimeCallers` |
| `debug.Stack()` | `Std.debugStack` |
| `os.Chmod(name, mode)`, `os.RemoveAll(path)` | `Std.osChmod`, `osRemoveAll` |
| `os.MkdirTemp(dir, pattern)` | `Std.osMkdirTemp` |
| `runtime.NumCPU()`, `runtime.Version()` | `Std.runtimeNumCPU`, `runtimeVersion` |
| `syscall.Getenv(key)` | `Std.osLookupEnv` (`Os.lean`): `os.LookupEnv` returns its results |

The calls on files, on the search path and on the stack are inputs: each one
takes a new tick (`World.fresh`), so a proof cannot equate two calls, and
nothing relates the result of one to a later `os.Stat`. The result and the
error are independent. For example, a proof does not know that the name from
`os.MkdirTemp` is empty when the error is not nil, and `exec.LookPath` can give
both a path and an error in Go (`exec.ErrDot`).

`runtime.NumCPU` and `runtime.Version` have one value for the run, as the
environment does. A proof does not know the value, not even that the number of
processors is positive.
-/
import Go2Lean.Os
import Go2Lean.Sub

open Std.WP

set_option linter.unusedVariables false

namespace Go2Lean

/-- The file names that match a pattern at a tick. -/
opaque globNames : Nat → GoString → Slice GoString := fun k _ => placeholderAt "globNames" k fun _ => default

/-- The path of a program at a tick. -/
opaque lookPathText : Nat → GoString → GoString := fun k _ => placeholderAt "lookPathText" k fun _ => default

/-- Return PCs available after skipping frames at this call. The model
makes no assumptions about addresses, inlining or stack depth. -/
opaque callerPCs : Nat → GoInt → Slice UInt64 :=
  fun k _ => placeholderAt "callerPCs" k fun _ => default

/-- The text of the stack of the goroutine at a tick. -/
opaque stackText : Nat → Slice UInt8 := fun k => placeholderAt "stackText" k fun _ => default

/-- The name of the new directory that `os.MkdirTemp(dir, pattern)` gives at a tick. -/
opaque tempDirText : Nat → GoString → GoString → GoString :=
  fun k _ _ => placeholderAt "tempDirText" k fun _ => default

/-- The number of processors that the process can use, read when it starts. -/
opaque cpuCount : Int64 := placeholder "cpuCount" fun _ => 1

/-- The version of Go that built the program. -/
opaque goVersionText : GoString := placeholder "goVersionText" fun _ => default

/-- The observations of one lookup, including the mapping for arbitrary PCs.
The handle has no address and cannot be passed back to Go. -/
structure RuntimeFunc where
  name : GoString
  fileLine : UInt64 → GoString × GoInt

/-- A lookup can fail. Separate lookups need not agree. -/
opaque funcAtPC : Nat → UInt64 → Option RuntimeFunc :=
  fun k _ => placeholderAt "funcAtPC" k fun _ => none

namespace Std

/-- Go `runtime.FuncForPC`. Status: havoc.
[Go 1.24.11, runtime/symtab.go](https://github.com/golang/go/blob/go1.24.11/src/runtime/symtab.go#L754-L777) -/
def runtimeFuncForPC (pc : UInt64) : GoIO (Option RuntimeFunc) := do
  return funcAtPC (← World.fresh) pc

theorem runtimeFuncForPC_run (pc : UInt64) (w : World) :
    (runtimeFuncForPC pc).run w = .ok (funcAtPC w.tick pc, {tick := w.tick + 1}) := rfl

@[spec] theorem runtimeFuncForPC_spec (pc : UInt64) :
    ⦃ fun _ => True ⦄ runtimeFuncForPC pc ⦃ fun _ _ => True ⦄ := by
  vcgen [runtimeFuncForPC, World.fresh]

/-- Go `(*runtime.Func).Name` returns the empty string on nil. -/
def runtimeFuncName (f : Option RuntimeFunc) : GoM GoString :=
  pure ((f.map RuntimeFunc.name).getD (.ofString ""))

@[spec] theorem runtimeFuncName_spec (f : Option RuntimeFunc) :
    ⦃ True ⦄ runtimeFuncName f ⦃ fun r => r = (f.map RuntimeFunc.name).getD (.ofString "") ⦄ := by
  vcgen [runtimeFuncName]

/-- Go `(*runtime.Func).FileLine` dereferences its receiver even for an invalid PC. -/
def runtimeFuncFileLine (f : Option RuntimeFunc) (pc : UInt64) : GoM (GoString × GoInt) :=
  match f with
  | some fn => pure (fn.fileLine pc)
  | none => throw (.panic "invalid memory address or nil pointer dereference")

@[spec] theorem runtimeFuncFileLine_spec (f : Option RuntimeFunc) (pc : UInt64) :
    ⦃ f ≠ none ⦄ runtimeFuncFileLine f pc
    ⦃ fun r => ∃ fn, f = some fn ∧ r = fn.fileLine pc ⦄ := by
  cases f <;> vcgen [runtimeFuncFileLine] <;> simp_all

/-- Go `filepath.Glob(pattern)`. Status: havoc.
[Go 1.24.11, path/filepath/match.go:243–245](https://github.com/golang/go/blob/go1.24.11/src/path/filepath/match.go#L243-L245) -/
def filepathGlob (pattern : GoString) : GoIO (Slice GoString × Option Err) := do
  let k ← World.fresh
  return (globNames k pattern, ioError k (GoString.ofString "glob") pattern)

theorem filepathGlob_run (w : World) (pattern : GoString) :
    (filepathGlob pattern).run w =
      .ok ((globNames w.tick pattern, ioError w.tick (GoString.ofString "glob") pattern), { tick := w.tick + 1 }) := rfl

@[spec] theorem filepathGlob_spec (pattern : GoString) :
    ⦃ fun _ => True ⦄ filepathGlob pattern ⦃ fun _ _ => True ⦄ := by
  vcgen [filepathGlob, World.fresh]

/-- Go `exec.LookPath(file)`. Status: havoc. It reads `PATH` and the files.
[Go 1.24.11, os/exec/lp_unix.go:52–86](https://github.com/golang/go/blob/go1.24.11/src/os/exec/lp_unix.go#L52-L86) -/
def execLookPath (file : GoString) : GoIO (GoString × Option Err) := do
  let k ← World.fresh
  return (lookPathText k file, ioError k (GoString.ofString "lookpath") file)

theorem execLookPath_run (w : World) (file : GoString) :
    (execLookPath file).run w =
      .ok ((lookPathText w.tick file, ioError w.tick (GoString.ofString "lookpath") file), { tick := w.tick + 1 }) := rfl

@[spec] theorem execLookPath_spec (file : GoString) :
    ⦃ fun _ => True ⦄ execLookPath file ⦃ fun _ _ => True ⦄ := by
  vcgen [execLookPath, World.fresh]

/-- Go `runtime.Callers(skip, pc)`. Status: havoc for the stack, exact
prefix write and result count for the supplied PCs. A zero-length buffer
always gives zero.
[Go 1.24.11, runtime/traceback.go](https://github.com/golang/go/blob/go1.24.11/src/runtime/traceback.go#L620-L653) -/
def runtimeCallers (skip : GoInt) (pc : Slice UInt64) : GoIO (GoInt × Slice UInt64) := do
  let src := callerPCs (← World.fresh) skip
  let r ← pc.copyInto src
  return r

theorem runtimeCallers_run (skip : GoInt) (pc : Slice UInt64) (w : World) :
    (runtimeCallers skip pc).run w =
      (do
        let r ← pc.copyInto (callerPCs w.tick skip)
        pure (r, {tick := w.tick + 1})) := rfl

@[spec] theorem runtimeCallers_spec (skip : GoInt) (pc : Slice UInt64) :
    ⦃ fun _ => True ⦄ runtimeCallers skip pc
    ⦃ fun r _ => 0 ≤ r.1.toInt ∧ r.1.toInt ≤ (pc.size : Int) ∧ r.2.size = pc.size ∧
      ∀ i : Nat, r.1.toInt ≤ (i : Int) → i < pc.size → r.2.at! i = pc.at! i ⦄ := by
  vcgen [runtimeCallers, World.fresh]
  case vc1 =>
    rename_i h
    rw [h.2.1]
    exact Int.natCast_nonneg _
  case vc2 =>
    rename_i h
    rw [h.2.1]
    exact Int.ofNat_le.mpr (Nat.min_le_left _ _)
  case vc3 =>
    rename_i h
    exact h.1
  case vc4 =>
    rename_i h i hn hi
    rw [h.2.1] at hn
    have bound := Int.ofNat_le.mp hn
    rw [h.2.2 i hi]
    split
    · rename_i hs
      exact False.elim (Nat.not_lt_of_ge bound (Nat.lt_min.mpr ⟨hi, hs⟩))
    · rfl

/-- Go `debug.Stack()`. Status: havoc. The addresses and the lines of the text
can differ for two calls.
[Go 1.24.11, runtime/debug/stack.go:23–32](https://github.com/golang/go/blob/go1.24.11/src/runtime/debug/stack.go#L23-L32) -/
def debugStack : GoIO (Slice UInt8) := do
  return stackText (← World.fresh)

theorem debugStack_run (w : World) :
    debugStack.run w = .ok (stackText w.tick, { tick := w.tick + 1 }) := rfl

@[spec] theorem debugStack_spec : ⦃ fun _ => True ⦄ debugStack ⦃ fun _ _ => True ⦄ := by
  vcgen [debugStack, World.fresh]

/-- Go `os.Chmod(name, mode)`. Status: havoc. The mode, a constant, is not in the model.
[Go 1.24.11, os/file.go:627–659](https://github.com/golang/go/blob/go1.24.11/src/os/file.go#L627-L659) -/
def osChmod (name : GoString) : GoIO (Option Err) := do
  return ioError (← World.fresh) (GoString.ofString "chmod") name

theorem osChmod_run (w : World) (name : GoString) :
    (osChmod name).run w =
      .ok (ioError w.tick (GoString.ofString "chmod") name, { tick := w.tick + 1 }) := rfl

@[spec] theorem osChmod_spec (name : GoString) : ⦃ fun _ => True ⦄ osChmod name ⦃ fun _ _ => True ⦄ := by
  vcgen [osChmod, World.fresh]

/-- Go `os.RemoveAll(path)`. Status: havoc.
[Go 1.24.11, os/path.go:73–75](https://github.com/golang/go/blob/go1.24.11/src/os/path.go#L73-L75) -/
def osRemoveAll (path : GoString) : GoIO (Option Err) := do
  return ioError (← World.fresh) (GoString.ofString "removeall") path

theorem osRemoveAll_run (w : World) (path : GoString) :
    (osRemoveAll path).run w =
      .ok (ioError w.tick (GoString.ofString "removeall") path, { tick := w.tick + 1 }) := rfl

@[spec] theorem osRemoveAll_spec (path : GoString) :
    ⦃ fun _ => True ⦄ osRemoveAll path ⦃ fun _ _ => True ⦄ := by
  vcgen [osRemoveAll, World.fresh]

/-- Go `os.MkdirTemp(dir, pattern)`. Status: havoc. The name is random.
[Go 1.24.11, os/tempfile.go:86–117](https://github.com/golang/go/blob/go1.24.11/src/os/tempfile.go#L86-L117) -/
def osMkdirTemp (dir pattern : GoString) : GoIO (GoString × Option Err) := do
  let k ← World.fresh
  return (tempDirText k dir pattern, ioError k (GoString.ofString "mkdirtemp") dir)

theorem osMkdirTemp_run (w : World) (dir pattern : GoString) :
    (osMkdirTemp dir pattern).run w =
      .ok ((tempDirText w.tick dir pattern, ioError w.tick (GoString.ofString "mkdirtemp") dir),
        { tick := w.tick + 1 }) := rfl

@[spec] theorem osMkdirTemp_spec (dir pattern : GoString) :
    ⦃ fun _ => True ⦄ osMkdirTemp dir pattern ⦃ fun _ _ => True ⦄ := by
  vcgen [osMkdirTemp, World.fresh]

/-- Go `runtime.NumCPU()`. Status: havoc. One value for the run.
[Go 1.24.11, runtime/debug.go:42–44](https://github.com/golang/go/blob/go1.24.11/src/runtime/debug.go#L42-L44) -/
def runtimeNumCPU : GoM Int64 := pure cpuCount

@[spec] theorem runtimeNumCPU_spec : ⦃ True ⦄ runtimeNumCPU ⦃ fun r => r = cpuCount ⦄ := by
  vcgen [runtimeNumCPU]

/-- Go `runtime.Version()`. Status: havoc. One value for the run.
[Go 1.24.11, runtime/extern.go:366–368](https://github.com/golang/go/blob/go1.24.11/src/runtime/extern.go#L366-L368) -/
def runtimeVersion : GoM GoString := pure goVersionText

@[spec] theorem runtimeVersion_spec : ⦃ True ⦄ runtimeVersion ⦃ fun r => r = goVersionText ⦄ := by
  vcgen [runtimeVersion]

end Std

end Go2Lean
