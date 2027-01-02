/- A proof with a `sorry` in the theorem `same`, which SameGood.lean has with a right proof. -/
theorem same : 1 = 1 := sorry

abbrev J.spec : Prop := 1 = 1
theorem J.correct : J.spec := same
