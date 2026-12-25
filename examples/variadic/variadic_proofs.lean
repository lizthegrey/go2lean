/-
Proofs of the contracts in Variadic.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.variadic.variadic_gen

open Go2Lean Std.WP

namespace examples.variadic

theorem Count.correct : Count.spec := by
  intro xs
  go_verify [Count]
go_spec Count.correct

theorem First.correct : First.spec := by
  intro d xs
  go_verify [First]
go_spec First.correct

theorem Three.correct : Three.spec := by
  intro a b c
  go_verify [Three]
go_spec Three.correct

theorem None.correct : None.spec := by
  go_verify [None]
go_spec None.correct

-- First gives element 0 of the new slice [a, b], which is a.
theorem FirstOf.correct : FirstOf.spec := by
  intro a b
  vcgen [FirstOf]
  all_goals (try go_fn_inst)
  all_goals (rename_i r h; simp [Slice.ofList] at h; exact h)
go_spec FirstOf.correct

theorem FirstOfSlice.correct : FirstOfSlice.spec := by
  intro s
  go_verify [FirstOfSlice]
go_spec FirstOfSlice.correct

theorem Zero.correct : Zero.spec := by
  intro xs
  vcgen [Zero]
  all_goals (try go_fn_inst)
  all_goals (go_norm <;> grind)
go_spec Zero.correct

theorem ZeroAll.correct : ZeroAll.spec := by
  intro a
  go_verify [ZeroAll]
go_spec ZeroAll.correct

theorem Unchanged.correct : Unchanged.spec := by
  intro x
  go_verify [Unchanged]
go_spec Unchanged.correct

end examples.variadic
