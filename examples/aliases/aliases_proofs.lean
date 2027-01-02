/-
Proofs of the contracts in Aliases.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.aliases.aliases_gen

open Go2Lean Std.WP

namespace examples.aliases

theorem Moved.correct : Moved.spec := by
  intro x y
  go_verify [Moved]
go_spec Moved.correct

theorem Inc.correct : Inc.spec := by
  intro a i
  go_verify [Inc]
go_spec Inc.correct

theorem SetFirst.correct : SetFirst.spec := by
  intro l v
  go_verify [SetFirst]
go_spec SetFirst.correct

theorem Fill.correct : Fill.spec := by
  intro a i j v
  vcgen [Fill]
  all_goals (try go_fn_inst)
  all_goals (try (go_norm <;> omega))
  all_goals go_norm
  all_goals go_nowrap
  all_goals try omega
  all_goals rename Int => t
  -- The loop is done: k is j - i, so the invariant covers the window.
  case vc8 =>
    obtain ⟨_, hin, _, _⟩ := ‹(_ ∧ _) ∧ _ ∧ _ ∧ _›
    exact hin t (by omega)
  case vc9 =>
    obtain ⟨_, _, hout, _⟩ := ‹(_ ∧ _) ∧ _ ∧ _ ∧ _›
    exact hout t (by omega)
  all_goals obtain ⟨_, _, hin, hout⟩ := ‹_ = _ ∧ (_ ∧ _) ∧ _ ∧ _›
  case vc26 => exact hin t (by omega)
  case vc27 => exact hout t (by omega)
  -- The loop step: w[k] is a[i + k], which is now v, and no other element
  -- changed.
  all_goals
    rename _ ∧ ∀ k : Nat, _ => hb
    rw [hb.2]
    by_cases h : t.toNat = i_1.toInt.toNat
  · simp [h]
  · simp only [h, ite_false]
    exact hin t (by omega)
  · omega
  · simp only [h, ite_false]
    exact hout t (by omega)
go_spec Fill.correct

end examples.aliases
