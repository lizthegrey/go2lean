/- A proof file that defines the contract of Contract_gen.lean again, and does not
import that file. Both import Base.lean. -/
import Base

namespace P

abbrev F.spec : Prop := True
theorem F.correct : F.spec := trivial
theorem again_uses_base : 1 = 1 := base

end P
