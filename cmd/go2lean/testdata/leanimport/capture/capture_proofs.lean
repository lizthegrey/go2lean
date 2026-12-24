import capture.capture_gen

open Go2Lean Std.WP

namespace capture

theorem F.correct : F.spec := by
  intro s
  go_verify [F, within, Bridge.within]
go_spec F.correct

end capture
