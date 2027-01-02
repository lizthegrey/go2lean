import near.near_gen
import quiet.quiet_proofs

open Go2Lean Std.WP

namespace near

theorem F.correct : F.spec := by
  intro s
  go_verify [F]
go_spec F.correct

end near
