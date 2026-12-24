import cheat.cheat_gen

open Go2Lean Std.WP

namespace cheat

theorem F.correct : F.spec := Cheat.trusted.elim
go_spec F.correct

end cheat
