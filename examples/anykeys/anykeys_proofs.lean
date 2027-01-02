/-
Proofs of the contracts of package anykeys.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.anykeys.anykeys_gen

open Go2Lean Std.WP

namespace examples.anykeys

theorem Put.correct : Put.spec := by
  intro s
  go_verify [Put]
go_spec Put.correct

theorem Types.correct : Types.spec := by
  intro n
  go_verify [Types]
go_spec Types.correct

theorem Literal.correct : Literal.spec := by
  intro a
  go_verify [Literal]
go_spec Literal.correct

theorem Delete.correct : Delete.spec := by
  intro n
  go_verify [Delete]
go_spec Delete.correct

attribute [local go_simp] known value

theorem Get.correct : Get.spec := by
  intro m k
  go_verify [Get]
go_spec Get.correct

theorem Use.correct : Use.spec := by
  intro s
  go_verify [Use]
go_spec Use.correct

theorem Port.correct : Port.spec := by
  intro m
  go_verify [Port]
go_spec Port.correct

end examples.anykeys
