/- A right proof with the theorems of two files. -/
import Base
import Other

abbrev H.spec : Prop := 1 = 1 ∧ 2 = 2
theorem H.correct : H.spec := ⟨base, other⟩
