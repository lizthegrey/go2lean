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
    obtain ⟨⟨hi2, _⟩, hall, hlt⟩ := hinv
    apply hall d ⟨hd.1, ?_⟩
    have hdd : d * d ≤ n.toInt := (Int.le_ediv_iff_mul_le (by omega)).mp hd.2
    have hii : n.toInt < i.toInt * i.toInt := (Int.ediv_lt_iff_lt_mul (by omega)).mp hlt
    false_or_by_contra
    have h1 : i.toInt * i.toInt ≤ d * d := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  -- i divides n: it is the divisor.
  case vc20 =>
    go_norm
    exact ⟨i.toInt, ⟨by omega, ‹_›⟩, ‹_›⟩
go_spec IsPrime.correct

theorem Isqrt.correct : Isqrt.spec := by
  intro n
  go_verify [Isqrt]
go_spec Isqrt.correct

end examples.numbers
