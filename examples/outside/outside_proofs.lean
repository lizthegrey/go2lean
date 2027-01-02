/-
Proofs of the contracts of package outside.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.outside.outside_gen

open Go2Lean Std.WP

namespace examples.outside

theorem Reset.correct : Reset.spec := by
  intro h0
  go_verify_heap [Reset]
go_spec Reset.correct

theorem Count.correct : Count.spec := by
  intro h0
  go_verify_heap [Count]
go_spec Count.correct

theorem Fill.correct : Fill.spec := by
  intro r b
  go_verify [Fill]
go_spec Fill.correct

theorem Set.correct : Set.spec := by
  intro r b n
  intro h0
  go_verify_heap [Set]
go_spec Set.correct

theorem Rounds.correct : Rounds.spec := by
  intro r n
  intro h0
  go_verify_heap [Rounds]
go_spec Rounds.correct

end examples.outside
