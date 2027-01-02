/-
Proofs of the contracts of package handlers.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.handlers.handlers_gen

open Go2Lean Std.WP

namespace examples.handlers

theorem Pick.correct : Pick.spec := by
  intro h d
  go_verify [Pick]
go_spec Pick.correct

theorem Fill.correct : Fill.spec := by
  intro c m
  go_verify [Fill]
go_spec Fill.correct

theorem Zero.correct : Zero.spec := by
  go_verify [Zero]
go_spec Zero.correct

theorem Last.correct : Last.spec := by
  intro hs
  go_verify [Last]
go_spec Last.correct

theorem OrNotFound.correct : OrNotFound.spec := by
  intro h
  go_verify [OrNotFound]
go_spec OrNotFound.correct

theorem Move.correct : Move.spec := by
  intro url
  go_verify [Move]
go_spec Move.correct

theorem Lookup.correct : Lookup.spec := by
  intro m name
  go_verify [Lookup]
go_spec Lookup.correct

end examples.handlers
