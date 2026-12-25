import measure.measure_gen

open Go2Lean Std.WP

namespace measure

attribute [local go_simp] left Measure.left_eq

theorem Count.correct : Count.spec := by
  intro n
  go_verify [Count]
go_spec Count.correct

theorem Len.correct : Len.spec := by
  intro x
  go_verify [Len]
go_spec Len.correct

end measure
