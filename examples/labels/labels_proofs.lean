/-
Proofs of the contracts of package labels.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.labels.labels_gen

open Go2Lean Std.WP

namespace examples.labels

theorem CountIn.correct : CountIn.spec := by
  intro a b
  go_verify [CountIn]
go_spec CountIn.correct

theorem Find.correct : Find.spec := by
  intro a x
  go_verify [Find]
go_spec Find.correct

theorem Digits.correct : Digits.spec := by
  intro n
  go_verify [Digits]
go_spec Digits.correct

theorem Words.correct : Words.spec := by
  intro a
  go_verify [Words]
go_spec Words.correct

end examples.labels
