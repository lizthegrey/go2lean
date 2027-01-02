/-
`fmt.Sprintf(format, args...)`: the arguments are the elements of a slice
(#1630). An element can hold a pointer, and the program can write the memory
behind it between two calls. fmt also calls the `Format`, `String` and `Error`
methods of the elements. So the text is not a function of the arguments of the
model: each call takes a new tick of the world, and a proof knows nothing of the
text, not even that two calls give the same one. It knows only that the text has
at most 2^61 bytes: no machine has the memory for more.
[Go 1.24.11, fmt/print.go](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L238-L243)
-/
import Go2Lean.Strings

open Std.WP

set_option linter.unusedVariables false

namespace Go2Lean

/-- The text that `fmt.Sprintf` makes of a slice of arguments at a tick. -/
opaque sprintfArgsText : Nat → { s : GoString // s.data.size ≤ 2 ^ 61 } :=
  fun k => placeholderAt "sprintfArgsText" k fun _ => ⟨default, by decide⟩

namespace Std

/-- Go `fmt.Sprintf(format, args...)`. Status: havoc. -/
def fmtSprintfArgs {α : Type} (format : GoString) (args : Slice α) : GoIO GoString := do
  return (sprintfArgsText (← World.fresh)).val

theorem fmtSprintfArgs_run {α : Type} (format : GoString) (args : Slice α) (w : World) :
    (fmtSprintfArgs format args).run w =
      .ok ((sprintfArgsText w.tick).val, { tick := w.tick + 1 }) := rfl

@[spec] theorem fmtSprintfArgs_spec {α : Type} (format : GoString) (args : Slice α) :
    ⦃ fun _ => True ⦄ fmtSprintfArgs format args ⦃ fun r _ => r.data.size ≤ 2 ^ 61 ⦄ := by
  vcgen [fmtSprintfArgs, World.fresh]
  exact (sprintfArgsText _).property

end Std

end Go2Lean
