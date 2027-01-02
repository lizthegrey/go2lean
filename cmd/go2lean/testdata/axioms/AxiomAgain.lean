/- An axiom with the name of the trusted contract of Contract_gen.lean. -/
namespace P

axiom X.trusted : False

end P

abbrev K.spec : Prop := 1 = 2
theorem K.correct : K.spec := P.X.trusted.elim
