import user.user_gen
import good.good_proofs

open Go2Lean Std.WP

namespace user

theorem G.correct : G.spec := by
  intro s
  vcgen [G]
  case vc1 => rfl
  all_goals simp_all only [good.within, Bridge.within]
  all_goals go_auto
go_spec G.correct

theorem Within.correct : Within.spec := by
  intro s n
  go_verify [Within]
go_spec Within.correct

end user
