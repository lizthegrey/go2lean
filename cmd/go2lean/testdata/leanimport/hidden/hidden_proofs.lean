import hidden.hidden_gen

open Go2Lean Std.WP

namespace hidden

theorem F.correct : F.spec := hidden.F.trusted.elim
go_spec F.correct

end hidden
