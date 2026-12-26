/-
Proofs of the contracts of package mayblock.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.mayblock.mayblock_gen

open Go2Lean Std.WP

namespace examples.mayblock

theorem Collatz.correct : Collatz.spec := by
  intro n
  go_verify [Collatz]
go_spec Collatz.correct

theorem Probe.correct : Probe.spec := by
  intro xs step want
  go_verify [Probe]
go_spec Probe.correct

theorem First.correct : First.spec := by
  intro xs want
  go_verify [First]
go_spec First.correct

theorem Gate.Wait.correct : Gate.Wait.spec := by
  intro g
  go_verify [Gate.Wait]
go_spec Gate.Wait.correct

end examples.mayblock
