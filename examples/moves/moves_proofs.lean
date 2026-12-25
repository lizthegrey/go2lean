/-
Proofs of the contracts in Moves.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.moves.moves_gen

open Go2Lean Std.WP

namespace examples.moves

theorem NewStack.correct : NewStack.spec := by
  intro n
  vcgen [NewStack]
  all_goals (try go_fn_inst)
  all_goals (go_norm <;> grind)
go_spec NewStack.correct

theorem Stack.Pop.correct : Stack.Pop.spec := by
  intro s
  vcgen [Stack.Pop]
  all_goals (try go_fn_inst)
  all_goals (go_norm <;> grind)
go_spec Stack.Pop.correct

theorem Stack.Replace.correct : Stack.Replace.spec := by
  intro s n
  go_verify [Stack.Replace]
go_spec Stack.Replace.correct

theorem Ends.correct : Ends.spec := by
  intro a
  go_verify [Ends]
go_spec Ends.correct

theorem Grown.correct : Grown.spec := by
  intro n v
  go_verify [Grown]
go_spec Grown.correct

theorem Counts.correct : Counts.spec := by
  intro k v
  go_verify [Counts]
go_spec Counts.correct

end examples.moves
