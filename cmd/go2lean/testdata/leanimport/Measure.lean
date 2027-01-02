import Go2Lean

/-- What is left to do. -/
def Measure.left (n i : Int) : Int := match n - i with
  | .ofNat k => k
  | .negSucc _ => 0

theorem Measure.left_eq (n i : Int) : left n i = max (n - i) 0 := by
  unfold left
  split
  · next k h => rw [h]; exact (Int.max_eq_left (Int.natCast_nonneg k)).symm
  · next k h => rw [h]; exact (Int.max_eq_right (Int.le_of_lt (Int.negSucc_lt_zero k))).symm
