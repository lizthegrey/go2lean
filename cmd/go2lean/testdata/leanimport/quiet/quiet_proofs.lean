import quiet.quiet_gen

open Go2Lean Std.WP

namespace quiet

theorem End.correct : End.spec := by
  intro s
  vcgen [End]
  all_goals simp only [Within, Bridge.within]
  go_vcs
go_spec End.correct

end quiet
