/-
Proofs of the contracts of package recovers.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.recovers.recovers_gen

open Go2Lean Std.WP

namespace examples.recovers

theorem recoverBlock.correct : recoverBlock.spec := by
  intro panicking e
  go_verify [recoverBlock]
go_spec recoverBlock.correct

theorem put.correct : put.spec := by
  intro dst di v
  go_verify_panic [put]
go_spec put.correct

theorem Copy.correct : Copy.spec := by
  intro dst src
  go_verify_panic [Copy]
go_spec Copy.correct

theorem fill.correct : fill.spec := by
  intro dst i src
  go_verify_panic [fill]
go_spec fill.correct

theorem Write.correct : Write.spec := by
  intro dst i src
  go_verify_panic [Write]
go_spec Write.correct

theorem Index.correct : Index.spec := by
  intro s i
  go_verify_panic [Index]
go_spec Index.correct

theorem Div.correct : Div.spec := by
  intro a b
  go_verify_panic [Div]
go_spec Div.correct

theorem quiet.correct : quiet.spec := by
  intro panicking
  go_verify [quiet]
go_spec quiet.correct

theorem First.correct : First.spec := by
  intro s
  go_verify_panic [First]
go_spec First.correct

theorem Plain.correct : Plain.spec := by
  go_verify [Plain]
go_spec Plain.correct

end examples.recovers
