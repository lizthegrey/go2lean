/-
Proofs of the contracts in Wordcount.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.wordcount.wordcount_gen

open Go2Lean Std.WP

namespace examples.wordcount

theorem Count.correct : Count.spec := by
  intro words
  vcgen [Count]
  all_goals try (go_norm <;> omega)
  all_goals go_norm
  -- The map is empty before the loop.
  case vc7 | vc8 => simp
  -- After the loop, i = len(words).
  case vc11 =>
    obtain ⟨_, _, _, hhas, _, _, _⟩ := ‹(_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _›
    exact hhas _ (by omega)
  case vc12 =>
    obtain ⟨_, _, _, _, _, hpos, _⟩ := ‹(_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _›
    exact hpos _ (by omega)
  case vc13 =>
    obtain ⟨_, _, _, _, hle, _, _⟩ := ‹(_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _›
    have := (hle _ ‹_›).2
    omega
  all_goals obtain ⟨_, _, hlive, _, hhas, hle, hpos⟩ := ‹_ = _ ∧ (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _›
  case vc16 | vc31 => exact hlive
  case vc33 => exact hhas _ ‹_›
  case vc34 => exact (hle _ ‹_›).1
  case vc35 => exact (hle _ ‹_›).2
  case vc36 => exact hpos _ ‹_›
  -- One iteration: counts[w]++ for w = words[i].
  all_goals
    obtain ⟨hlive', hget, hsize1, hsize2⟩ := ‹_ ∧ (∀ j : GoString, _) ∧ _ ∧ _›
    have hw := hle i.toInt (by omega)
    -- The old count of w is from 0 to i, so old + 1 does not overflow.
    have hadd : ((counts.get? words.data[i.toInt.toNat]!).getD default + 1 : Int64).toInt =
        ((counts.get? words.data[i.toInt.toNat]!).getD default).toInt + 1 := by
      have h1 : (1 : Int64).toInt = 1 := rfl
      rw [Int64.toInt_add, h1]
      exact Go2Lean.bmod_of_range (by omega) (by omega)
  case vc22 => exact hlive'
  case vc23 =>
    by_cases hh : (counts.get? words.data[i.toInt.toNat]!).isSome = true
    · have := hsize1 hh; omega
    · have := hsize2 (by simpa using hh); omega
  all_goals
    rename Int => j
    rw [hget]
  case vc25 | vc26 =>
    have := hle j ‹_›
    split
    · simp only [Option.getD_some, hadd]; omega
    · omega
  -- Another word than w is at an index below i.
  all_goals
    split
  · simp
  · rename_i hne
    refine hhas j ⟨by omega, ?_⟩
    rcases Int.lt_or_eq_of_le (Int.lt_add_one_iff.mp (‹0 ≤ j ∧ _›).2) with h | h
    · exact h
    · subst h; exact absurd rfl hne
  · simp only [Option.getD_some, hadd]; omega
  · rename_i hne
    refine hpos j ⟨by omega, ?_⟩
    rcases Int.lt_or_eq_of_le (Int.lt_add_one_iff.mp (‹0 ≤ j ∧ _›).2) with h | h
    · exact h
    · subst h; exact absurd rfl hne
go_spec Count.correct

theorem Total.correct : Total.spec := by
  intro counts
  go_verify [Total]
go_spec Total.correct

theorem StockTotal.correct : StockTotal.spec := by
  intro s
  go_verify [StockTotal]
go_spec StockTotal.correct

theorem NameRunes.correct : NameRunes.spec := by
  intro s
  go_verify [NameRunes]
go_spec NameRunes.correct

theorem EmptyIndex.correct : EmptyIndex.spec := by
  intro words extra
  go_verify [EmptyIndex]
go_spec EmptyIndex.correct

end examples.wordcount
