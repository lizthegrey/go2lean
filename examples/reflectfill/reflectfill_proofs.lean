import examples.reflectfill.reflectfill_gen

open Go2Lean Std.WP Go2Lean.ReflectTree

namespace examples.reflectfill

theorem filled_zero (h0 : Mem) (v : Value) (text : GoString) : filled h0 h0 v 0 text := by
  intro k _
  rw [ite_eq_right]
  simp only [Int64.toInt_zero]
  omega

/-- The turn for a field that the program can set, whose kind is string. -/
theorem filled_set {h h0 : Mem} {v : Value} {i j : Int64} {text : GoString} (hf : filled h h0 v i text)
    (hs : v.Kind = .struct) (hi : 0 ≤ i.toInt) (hn : i.toInt < v.fields.length) (hj : j.toInt = i.toInt + 1)
    (hat : (v.field i.toInt.toNat).at h.reflect ≠ none)
    (hc : (v.field i.toInt.toNat).CanSet = true) (hk : (v.field i.toInt.toNat).Kind = .string) :
    filled { h with reflect := h.reflect.set (v.field i.toInt.toNat) (.string text) } h0 v j text := by
  intro k hkl
  by_cases e : i.toInt.toNat = k
  · subst e
    rw [at_set_field hat, ite_eq_left ⟨by omega, hc, hk⟩]
  · rw [at_set_field_ne hs (by omega) hkl e, hf k hkl]
    have : ((k : Int) < j.toInt) = ((k : Int) < i.toInt) := propext (by omega)
    simp only [this]

/-- The turn for each other field. -/
theorem filled_skip {h h0 : Mem} {v : Value} {i j : Int64} {text : GoString} (hf : filled h h0 v i text)
    (hj : j.toInt = i.toInt + 1)
    (hc : ¬ ((v.field i.toInt.toNat).CanSet = true ∧ (v.field i.toInt.toNat).Kind = .string)) :
    filled h h0 v j text := by
  intro k hkl
  rw [hf k hkl]
  by_cases e : i.toInt.toNat = k
  · subst e
    rw [ite_eq_right (fun h => hc h.2), ite_eq_right (fun h => hc h.2)]
  · have : ((k : Int) < j.toInt) = ((k : Int) < i.toInt) := propext (by omega)
    simp only [this]

theorem all_of_filled {h h0 : Mem} {v : Value} {i : Int64} {text : GoString} (hf : filled h h0 v i text)
    (hn : v.fields.length ≤ i.toInt) : all h h0 v text := by
  intro k hkl
  rw [hf k hkl]
  have : ((k : Int) < i.toInt) = True := eq_true (by omega)
  simp only [this, true_and]

theorem succ_toInt {i : Int64} {n : Nat} (h0 : 0 ≤ i.toInt) (h : i.toInt < n) (hn : n < 2 ^ 63) :
    (i + 1).toInt = i.toInt + 1 := by
  go_norm <;> omega

theorem fill.correct : fill.spec := by
  intro v text
  intro h0
  apply Go2Lean.Heap.triple_at
  intro go_pre
  obtain ⟨hok, hs⟩ := go_pre
  have hlen := hok.fields_lt hs
  -- A field is in the tree at each turn.
  have hat : ∀ {h : Mem} (i : Int64), filled h h0 v i text → ∀ k, k < v.fields.length →
      (v.field k).at h.reflect ≠ none := by
    intro h i hf k hk
    rw [hf k hk]
    split
    · simp
    · exact (hok.field hs hk).at_ne
  have zero := filled_zero h0 v text
  vcgen [fill]
  all_goals go_zeta
  all_goals go_mem
  all_goals try simp only [Lean.Order.meet_apply, Lean.Order.meet_prop_eq_and, fields] at *
  all_goals try (obtain ⟨_, _, ⟨⟨hi, hn⟩, hf⟩, he⟩ := ‹_ ∧ _ ∧ (_ ∧ filled ..) ∧ _›)
  all_goals try (obtain ⟨_, ⟨⟨hi, hn⟩, hf⟩, he⟩ := ‹_ ∧ (_ ∧ filled ..) ∧ _›)
  -- The turns of the loop.
  case vc14 | vc16 | vc18 =>
    have hlt : i.toInt < (Value.fields v).length := (‹_ = Kind.struct ∧ 0 ≤ i.toInt ∧ _›).2.2
    have hj : (i + 1).toInt = i.toInt + 1 := succ_toInt hi hlt hlen
    have hk : i.toInt.toNat < (Value.fields v).length := by omega
    refine ⟨‹_›, ⟨⟨by rw [hj]; omega, by rw [hj]; exact hlt⟩, ?_⟩, fun h => absurd h (by decide)⟩
    first
      | exact filled_set hf hs hi hlt hj (hat _ hf _ hk) ‹_› (‹_ ∧ _ = Kind.string ∧ _›).2.1
      | exact filled_skip hf hj (by simp_all [Value.goKind_eq, Kind.num_string])
  all_goals first
    | assumption
    | exact all_of_filled hf (by have := he trivial; omega)
    | exact hat _ hf _ (by omega)
    | go_vcs
go_spec fill.correct

theorem Fill.correct : Fill.spec := by
  intro spec text
  intro h0
  apply Go2Lean.Heap.triple_at
  intro go_pre
  obtain ⟨harg, _⟩ := go_pre
  have hok : spec.Kind = .ptr → Value.ok spec h0.reflect := by
    intro hk
    refine harg.ok ?_
    rintro rfl
    cases hk
  have hel : spec.Kind = .ptr → (Value.elem spec h0.reflect).Kind = .struct → (Value.elem spec h0.reflect).ok h0.reflect := by
    intro hk hs
    refine (hok hk).elem ?_
    intro e
    rw [e] at hs
    cases hs
  vcgen [Fill]
  all_goals go_zeta
  all_goals go_mem
  all_goals try simp only [Value.goKind_eq, Kind.num_ptr, Kind.num_struct] at *
  all_goals first
    | assumption
    | rfl
    | exact (hok (Classical.not_not.mp ‹¬¬ _ = Kind.ptr›)).at_ne
    | exact ⟨hel (Classical.not_not.mp ‹¬¬ _ = Kind.ptr›) (Classical.not_not.mp ‹¬¬ _ = Kind.struct›),
        Classical.not_not.mp ‹¬¬ _ = Kind.struct›⟩
    | (simp_all [toStruct, set']; done)
go_spec Fill.correct

end examples.reflectfill
