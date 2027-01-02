/-
Proofs of the contracts in Binsearch.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.binsearch.binsearch_gen

open Go2Lean Std.WP

namespace examples.binsearch

theorem Search.correct : Search.spec := by
  intro a target
  vcgen [Search]
  -- The bounds, the termination measure, no overflow, no panic, and the loop
  -- start, with nothing on either side.
  all_goals try (go_norm <;> omega)
  all_goals
    go_norm
    rename Int => k
    rename ∀ i j : Int, _ => hs
  -- At the end, lo = hi: the two sides of the invariant give the contract.
  case vc8 =>
    obtain ⟨_, hlo, _, _⟩ := ‹((_ ∧ _) ∧ _) ∧ _ ∧ _ ∧ _›
    exact hlo k (by omega)
  case vc9 =>
    obtain ⟨_, _, hhi, _⟩ := ‹((_ ∧ _) ∧ _) ∧ _ ∧ _ ∧ _›
    exact hhi k (by omega)
  all_goals obtain ⟨_, ⟨⟨_, _⟩, _⟩, hlo, hhi⟩ := ‹_ ∧ ((_ ∧ _) ∧ _) ∧ _ ∧ _›
  -- a[mid] < target, thus lo := mid + 1.
  case vc16 =>
    by_cases hkl : k < lo.toInt
    · exact hlo k (by omega)
    · have := hs k (lo.toInt + (hi.toInt - lo.toInt) / 2) (by omega)
      omega
  -- target <= a[mid], thus hi := mid.
  case vc23 =>
    have := hs (lo.toInt + (hi.toInt - lo.toInt) / 2) k (by omega)
    omega
  -- The other side of the invariant does not change.
  case vc17 | vc28 => exact hhi k (by omega)
  case vc22 | vc27 => exact hlo k (by omega)
go_spec Search.correct

end examples.binsearch
