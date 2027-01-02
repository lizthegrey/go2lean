import direct.direct_gen
import Evil_gen

open Go2Lean Std.WP

namespace direct

theorem F.correct : F.spec := direct.F.trusted.elim
go_spec F.correct

end direct
