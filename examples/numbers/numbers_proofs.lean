import examples.numbers.numbers_gen

open Go2Lean Std.WP

namespace examples.numbers

theorem Gcd.correct : Gcd.spec := by
  intro a b
  go_verify [Gcd]
go_spec Gcd.correct

theorem IsPrime.correct : IsPrime.spec := by
  intro n
  vcgen [IsPrime]
  all_goals (try go_auto)
  -- The loop is done, with n / i < i: a divisor d with d ≤ n / d is less
  -- than i, and the invariant says that no such d divides n.
  case vc9 =>
    go_norm
    rename_i d _ _ _ hd _ hinv
    obtain ⟨⟨⟨hi2, _⟩, hall⟩, hlt⟩ := hinv
    apply hall d ⟨hd.1, ?_⟩
    have hdd : d * d ≤ n.toInt := (Int.le_ediv_iff_mul_le (by omega)).mp hd.2
    have hii : n.toInt < i.toInt * i.toInt := (Int.ediv_lt_iff_lt_mul (by omega)).mp hlt
    false_or_by_contra
    have h1 : i.toInt * i.toInt ≤ d * d := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  -- The return: i divides n, and i ≤ n / i.
  case vc20 =>
    go_norm
    rename_i hn hdvd hinv hle
    obtain ⟨_, hall, hret, _⟩ := hinv
    obtain ⟨⟨hi2, _⟩, _⟩ := hall hret
    have hq : n.toInt / i.toInt < 2 ^ 63 := Int.lt_of_le_of_lt (Int.ediv_le_self _ (by omega)) (by omega)
    have hq0 : 0 ≤ n.toInt / i.toInt := Int.ediv_nonneg (by omega) (by omega)
    rw [Int.bmod_eq_of_le (by omega) (by omega)] at hle
    exact ⟨i.toInt, ⟨hi2, hle⟩, hdvd⟩
  -- A step: i ≤ n / i, so i + 1 does not overflow.
  case vc22 =>
    go_norm
    rename_i hinv hle _ _ _ _ _ _ _ hn _
    obtain ⟨hmb, hall, hret, _⟩ := hinv
    obtain ⟨⟨hi2, hin⟩, _⟩ := hall hret
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hle
    have hq : n.toInt / i.toInt * i.toInt ≤ n.toInt := Int.ediv_mul_le _ (by omega)
    have hq0 : 0 ≤ n.toInt / i.toInt := Int.ediv_nonneg (by omega) (by omega)
    have hq1 : n.toInt / i.toInt ≤ n.toInt := Int.ediv_le_self _ (by omega)
    rw [Int.bmod_eq_of_le (by omega) (by omega)] at hle
    have : i.toInt * 2 ≤ n.toInt := by
      have := Int.mul_le_mul_of_nonneg_right hle (show 0 ≤ i.toInt by omega)
      have := Int.mul_le_mul_of_nonneg_left hi2 (show 0 ≤ i.toInt by omega)
      omega
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
    omega
go_spec IsPrime.correct

theorem Isqrt.correct : Isqrt.spec := by
  intro n
  go_verify [Isqrt]
go_spec Isqrt.correct

theorem SumMax.correct : SumMax.spec := by
  intro xs
  go_verify [SumMax]
go_spec SumMax.correct

theorem Lookup.correct : Lookup.spec := by
  intro xs idx x
  go_verify [Lookup]
go_spec Lookup.correct

end examples.numbers
