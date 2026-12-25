/-
Proofs of the contracts in Sort.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.sort.sort_gen

open Go2Lean Std.WP

namespace examples.sort

set_option maxHeartbeats 1000000 in
theorem InsertionSort.correct : InsertionSort.spec := by
  intro a
  vcgen [InsertionSort]
  -- Bounds, termination, no overflow and no panic.
  all_goals try (go_norm <;> omega)
  -- The elements stay the same, in a different order.
  case vc2 => exact List.Perm.refl _
  case vc42 =>
    go_norm
    obtain ⟨_, _, ⟨_, hperm⟩, _⟩ := ‹_ ∧ ((_ ∧ _) ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ ∧ _›
    obtain ⟨_, _, hrperm⟩ := ‹_ ∧ (∀ k : Nat, _) ∧ List.Perm _ _›
    exact hrperm.trans hperm
  case vc5 | vc11 | vc18 | vc28 | vc50 | vc57 => go_norm; simp_all
  all_goals rename_i p q hpq
  -- The outer loop starts: a[0..1) is sorted.
  case vc3 =>
    go_norm
    obtain rfl : p = q := by omega
    exact Int.le_refl _
  -- The outer loop ends: i ≥ len(a), so all of a is sorted.
  case vc6 =>
    go_norm
    obtain ⟨_, _, hs, _⟩ := ‹_ ∧ (_ ∧ _) ∧ (∀ p q : Int, _) ∧ _›
    exact hs p q (by omega)
  -- The inner loop starts with j = i.
  case vc12 | vc58 =>
    go_norm
    obtain ⟨_, _, _, hs⟩ := ‹_ ∧ _ ∧ (_ ∧ _) ∧ ∀ p q : Int, _›
    exact hs p q (by omega)
  case vc13 =>
    go_norm
    obtain rfl : p = q := by omega
    exact Int.le_refl _
  -- The inner loop ends: a[0..i] is sorted, which is the outer invariant for i+1.
  case vc19 =>
    go_norm
    obtain ⟨⟨⟨hj0, hji⟩, hi⟩, _, h1, h2, h3, hexit⟩ := ‹((_ ∧ _) ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _›
    obtain ⟨⟨⟨hp, hpq⟩, hq⟩, _⟩ := hpq
    by_cases hqj : q < j.toInt
    · exact h1 p q ⟨⟨hp, hpq⟩, hqj⟩
    by_cases hpj : j.toInt ≤ p
    · exact h2 p q ⟨⟨hpj, hpq⟩, by omega⟩
    by_cases hqj' : j.toInt < q
    · exact h3 p q ⟨⟨⟨hp, by omega⟩, hqj'⟩, by omega⟩
    -- p < j = q: a[p] ≤ a[j-1] ≤ a[j].
    obtain rfl : q = j.toInt := by omega
    have := h1 p (j.toInt - 1)
    by_cases hpe : p = j.toInt - 1
    · subst hpe; omega
    · omega
  all_goals
    go_norm
    obtain ⟨_, _, _, h1, h2, h3⟩ := ‹_ ∧ ((_ ∧ _) ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _ ∧ _›
  -- The inner loop ends because a[j-1] ≤ a[j], or because j = 0.
  case vc29 => exact h1 p q hpq
  case vc30 | vc52 => exact h2 p q hpq
  case vc31 => exact h3 p q hpq
  -- One step: a[j-1] > a[j], swap them, j := j - 1. The swap changes only
  -- a[j-1] and a[j]. In each case, one or two instances of the old invariants
  -- give the new one.
  all_goals
    obtain ⟨_, hr, _⟩ := ‹_ ∧ (∀ k : Nat, _) ∧ List.Perm _ _›
    rw [hr p.toNat, hr q.toNat]
  -- a[0..j-1) is sorted: the swap does not change it.
  case vc43 =>
    repeat' split
    all_goals (have := h1 p q; omega)
  -- a[j-1..i] is sorted: the new a[j-1] is the old a[j], which is the
  -- smallest of a[j-1..i].
  case vc44 =>
    repeat' split
    all_goals (have := h2 p q; have := h2 j.toInt q; have := h3 (j.toInt - 1) q; omega)
  -- Across j-1: the new a[j] is the old a[j-1], which is at least a[0..j-1).
  case vc45 =>
    repeat' split
    all_goals (have := h1 p (j.toInt - 1); have := h3 p q; omega)
go_spec InsertionSort.correct

end examples.sort
