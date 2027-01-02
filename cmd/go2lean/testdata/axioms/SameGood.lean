/- A right proof, with a theorem of a file that Right.lean imports too. SameBad.lean
has a theorem with the name `same` too. -/
import Base

theorem same : 1 = 1 := rfl

abbrev I.spec : Prop := 1 = 1 ∧ 1 = 1
theorem I.correct : I.spec := ⟨same, base⟩
