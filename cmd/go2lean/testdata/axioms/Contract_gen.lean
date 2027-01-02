/- The model of a function with a false contract, and of one with a trusted contract. -/
import Base

namespace P

abbrev F.spec : Prop := 1 = 2
theorem uses_base : 1 = 1 := base

abbrev X.spec : Prop := 1 = 2
axiom X.trusted : X.spec

end P
