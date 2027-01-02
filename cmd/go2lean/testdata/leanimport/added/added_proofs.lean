import added.added_gen

open Go2Lean Std.WP

namespace added

theorem F.correct : F.spec := added.F.trusted.elim
go_spec F.correct

end added
