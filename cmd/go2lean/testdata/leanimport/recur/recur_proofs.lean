import recur.recur_gen

open Go2Lean Std.WP

namespace recur

attribute [local go_simp] left Measure.left_eq

theorem Find.correct_below (bound : Nat) : Find.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro b x below
    rw [Find]
    try dsimp only
    go_verify [ih]

theorem Find.correct : Find.spec := fun b x =>
  (Find.correct_below (Find.measure b x + 1)) b x (Nat.lt_succ_self _)
go_spec Find.correct

end recur
