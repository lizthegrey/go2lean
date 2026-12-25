import broken.broken_gen

open Go2Lean Std.WP

namespace broken

theorem F.correct : F.spec := by
  intro s
  vcgen [F]
  all_goals simp only [within, Bridge.within]
  go_vcs
go_spec F.correct

end broken
