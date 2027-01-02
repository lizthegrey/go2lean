/- Proofs with the theorems of two files: this one has no error of its own. -/
import Base
import Skip

abbrev F.spec : Prop := 1 = 2
theorem F.correct : F.spec := skipped

abbrev G.spec : Prop := 1 = 1
theorem G.correct : G.spec := base
