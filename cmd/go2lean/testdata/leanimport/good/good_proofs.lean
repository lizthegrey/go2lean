import good.good_gen

open Go2Lean Std.WP

namespace good

theorem F.correct : F.spec := by
  intro t s
  vcgen [F]
  all_goals simp only [within, Bridge.within, half, Bridge.half]
  go_vcs
go_spec F.correct

end good
