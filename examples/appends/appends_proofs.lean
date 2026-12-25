/-
Proofs of the contracts of package appends.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.appends.appends_gen

open Go2Lean Std.WP

namespace examples.appends

theorem Concat.correct : Concat.spec := by
  intro a b
  go_verify [Concat]
go_spec Concat.correct

theorem Twice.correct : Twice.spec := by
  intro a
  vcgen [Twice]
  all_goals (try go_fn_inst)
  all_goals (go_norm <;> grind)
go_spec Twice.correct

theorem Buf.Write.correct : Buf.Write.spec := by
  intro b p
  go_verify [Buf.Write]
go_spec Buf.Write.correct

theorem Buf.WriteString.correct : Buf.WriteString.spec := by
  intro b s
  go_verify [Buf.WriteString]
go_spec Buf.WriteString.correct

theorem AppendAll.correct : AppendAll.spec := by
  intro p xs
  go_verify [AppendAll]
go_spec AppendAll.correct

theorem Rotated.correct : Rotated.spec := by
  intro a
  vcgen [Rotated]
  all_goals (try go_fn_inst)
  all_goals (go_norm <;> grind)
go_spec Rotated.correct

theorem Joined.correct : Joined.spec := by
  intro p s
  go_verify [Joined]
go_spec Joined.correct

theorem AppendKey.correct : AppendKey.spec := by
  intro b k
  go_verify [AppendKey]
go_spec AppendKey.correct

theorem AppendEntry.correct : AppendEntry.spec := by
  intro b k v
  go_verify [AppendEntry]
go_spec AppendEntry.correct

theorem AppendKeys.correct : AppendKeys.spec := by
  intro b ks
  vcgen [AppendKeys]
  all_goals (try go_fn_inst)
  all_goals (try go_norm)
  all_goals (try omega)
  -- The bounds of b after a key: the key k = ks[i] has fewer than 100
  -- bytes, by the precondition at i.
  all_goals (try (
    have hks := (‹(_ ∧ _) ∧ _›).2
    have := hks i.toInt ⟨by omega, by omega⟩
    omega))
  all_goals grind
go_spec AppendKeys.correct

theorem Table.correct : Table.spec := by
  intro name k v
  go_verify [Table]
go_spec Table.correct

end examples.appends
