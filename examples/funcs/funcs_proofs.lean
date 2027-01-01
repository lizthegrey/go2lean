/-
Proofs of the contracts in Funcs.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.funcs.funcs_gen

open Go2Lean Std.WP

namespace examples.funcs

theorem Twice.correct : Twice.spec := by
  intro f x
  have h_f := fun a0 => GoM.triple_returns (GoFunc.call1 f a0)
  go_verify [Twice]
go_spec Twice.correct

set_option maxHeartbeats 1000000 in
theorem Map.correct : Map.spec := by
  intro f a
  have h_f := fun a0 => GoM.triple_returns (GoFunc.call1 f a0)
  vcgen [Map]
  all_goals (try go_fn_inst)
  -- The loop step: the new element is f(a[i]), the others did not change.
  case vc17 =>
    go_norm
    have hv := GoM.valueD_eq_of (d := (0 : Int64)) ‹GoFunc.call1 f a.data[_]! = pure _›
    have hinv := ‹Int.toNat _ = _ ∧ _›
    have hset := ‹_ = out.data.size ∧ _›
    rw [hset.2]
    split
    · rename_i h
      rw [h, hv]
    · exact hinv.2.2 _ ⟨by omega, by omega⟩
  all_goals (go_norm <;> grind)
go_spec Map.correct

theorem AddAll.correct : AddAll.spec := by
  intro a n
  vcgen [AddAll]
  -- The function literal does not panic.
  case vc1 => simp
  -- The length of the result.
  case vc2 =>
    rename_i hpre s hs
    exact hs.1
  -- Each element: the result of Map at a[i] is a[i] + n, and it does not overflow.
  case vc3 =>
    rename_i hpre s hs i hi
    have hp := hpre i hi
    have h2 := hs.2 i hi
    simp only [GoM.valueD_pure, Int64.ofInt_toInt] at h2
    go_norm
    rw [h2]
go_spec AddAll.correct

theorem Adder.correct : Adder.spec := by
  intro n
  go_verify [Adder]
go_spec Adder.correct

theorem CountAbove.correct : CountAbove.spec := by
  intro a t
  go_verify [CountAbove]
go_spec CountAbove.correct

theorem SortByAge.correct : SortByAge.spec := by
  intro people
  go_verify [SortByAge]
go_spec SortByAge.correct

theorem SortStableByAge.correct : SortStableByAge.spec := by
  intro people
  go_verify [SortStableByAge]
go_spec SortStableByAge.correct

theorem SortDesc.correct : SortDesc.spec := by
  intro a
  go_verify [SortDesc]
go_spec SortDesc.correct

theorem SortStableDesc.correct : SortStableDesc.spec := by
  intro a
  go_verify [SortStableDesc]
go_spec SortStableDesc.correct

/-- The function that `sort.Search` calls is false and then true, because `a` is
sorted: if `x ≤ a[k1]`, then `x ≤ a[k2]` for `k1 ≤ k2`. -/
theorem FirstAtLeast.mono (a : Slice Int64) (x : Int64)
    (hs : ∀ i j : Int, (0 ≤ i ∧ i ≤ j) ∧ j < a.size → (a.at! i.toNat).toInt ≤ (a.at! j.toNat).toInt) :
    ∀ k1 k2 : Int, 0 ≤ k1 → k1 ≤ k2 → k2 < Int64.toInt a.len →
      GoM.valueD (do let l ← a.get (Int64.ofInt k1); pure (decide (x ≤ l))) false = true →
      GoM.valueD (do let l ← a.get (Int64.ofInt k2); pure (decide (x ≤ l))) false = true := by
  intro k1 k2 h1 h2 h3 hv
  simp only [Slice.toInt_len] at h3
  rw [Std.slice_get_ofInt a k1 h1 (by omega)] at hv
  rw [Std.slice_get_ofInt a k2 (by omega) h3]
  have := hs k1 k2 ⟨⟨h1, h2⟩, h3⟩
  simp only [Int64.le_iff_toInt_le, GoM.valueD, bind, Except.bind, pure, Except.pure,
    decide_eq_true_eq] at hv ⊢
  omega

set_option maxHeartbeats 1000000 in
theorem FirstAtLeast.correct : FirstAtLeast.spec := by
  intro a x
  vcgen [FirstAtLeast]
  -- The function that sort.Search calls does not panic for an index in range.
  case vc1 =>
    go_norm
    simp_all
  case vc2 =>
    go_norm
    omega
  case vc3 =>
    go_norm
    simp_all
  -- An index before the result: a[k] < x.
  case vc4 =>
    rename_i hsorted r hpost k hk
    have hl := Slice.toInt_len a
    have hsz : (a.size : Int) = a.data.size := rfl
    obtain ⟨_, _, _, himp⟩ := hpost
    have key := (himp (FirstAtLeast.mono a x hsorted)).1 k hk.1 (by omega)
    rw [Std.slice_get_ofInt a k hk.1 (by omega)] at key
    simp only [Int64.le_iff_toInt_le, GoM.valueD, bind, Except.bind, pure, Except.pure,
      decide_eq_false_iff_not, Slice.at!] at key
    omega
  -- The result: x ≤ a[result].
  case vc5 =>
    rename_i hsorted r hpost hlt
    have hl := Slice.toInt_len a
    have hsz : (a.size : Int) = a.data.size := rfl
    obtain ⟨_, _, _, himp⟩ := hpost
    have key := (himp (FirstAtLeast.mono a x hsorted)).2 (by simpa using hlt)
    rw [Std.slice_get_ofInt a r.toInt (by omega) hlt] at key
    simp only [Int64.le_iff_toInt_le, GoM.valueD, bind, Except.bind, pure, Except.pure,
      decide_eq_true_eq, Slice.at!] at key
    go_norm
    omega
go_spec FirstAtLeast.correct

theorem HasNegative.correct : HasNegative.spec := by
  intro a
  go_verify [HasNegative]
go_spec HasNegative.correct

theorem FirstNegative.correct : FirstNegative.spec := by
  intro a
  go_verify [FirstNegative]
go_spec FirstNegative.correct

set_option maxHeartbeats 1000000 in
theorem KeepNonNegative.correct : KeepNonNegative.spec := by
  intro a
  vcgen [KeepNonNegative]
  all_goals (try go_nodeep go_fn_inst)
  -- A non-negative element of a is in the result.
  case vc4 =>
    go_norm
    obtain ⟨_, _, _, h⟩ := ‹_ ∧ _ ∧ _ ∧ _›
    have hx := ‹(_ ∧ _) ∧ _›
    exact h _ hx.1 hx.2
  go_vcs
go_spec KeepNonNegative.correct

theorem Compose.correct : Compose.spec := by
  intro f g x
  have h_f := fun a0 => GoM.triple_returns (GoFunc.call1 f a0)
  have h_g := fun a0 => GoM.triple_returns (GoFunc.call1 g a0)
  go_verify [Compose]
go_spec Compose.correct

theorem Double.correct : Double.spec := by
  intro x
  go_verify [Double]
go_spec Double.correct

theorem DoubleTwice.correct : DoubleTwice.spec := by
  intro x
  vcgen [DoubleTwice]
  -- Double does not panic, for each argument.
  case vc1 =>
    exact (GoM.ok_of_triple (Double.correct _) trivial).elim fun r hr => ⟨r, hr.1⟩
  -- The value of Double at x and at 2 * x.
  case vc2 =>
    rename_i hx r hr
    obtain ⟨v1, h1, p1⟩ := GoM.ok_of_triple (Double.correct x) trivial
    obtain ⟨v2, h2, p2⟩ := GoM.ok_of_triple (Double.correct v1) trivial
    simp only [Int64.ofInt_toInt, GoFunc.call1_some, GoM.valueD_eq_of h1, GoM.valueD_eq_of h2] at hr
    go_norm
    have := p1 (by omega)
    have := p2 (by omega)
    omega
go_spec DoubleTwice.correct

theorem FirstNegativeIndex.correct : FirstNegativeIndex.spec := by
  intro a
  go_verify [FirstNegativeIndex]
go_spec FirstNegativeIndex.correct

theorem LastIndex.correct : LastIndex.spec := by
  intro a
  go_verify [LastIndex]
go_spec LastIndex.correct

theorem DoubleThenInc.correct : DoubleThenInc.spec := by
  intro x
  vcgen [DoubleThenInc]
  -- Double does not panic, for each argument.
  case vc1 =>
    exact (GoM.ok_of_triple (Double.correct _) trivial).elim fun r hr => ⟨r, hr.1⟩
  -- The function literal does not panic.
  case vc2 => simp
  -- The value of Double at x, and of the function literal at 2 * x.
  case vc3 =>
    rename_i hx r hr
    obtain ⟨v1, h1, p1⟩ := GoM.ok_of_triple (Double.correct x) trivial
    simp only [Int64.ofInt_toInt, GoFunc.call1_some, GoM.valueD_eq_of h1, GoM.valueD_pure] at hr
    go_norm
    have := p1 (by omega)
    omega
go_spec DoubleThenInc.correct

theorem SortPeople.correct : SortPeople.spec := by
  intro people
  go_verify [SortPeople]
go_spec SortPeople.correct

theorem SortPeopleOldest.correct : SortPeopleOldest.spec := by
  intro people
  go_verify [SortPeopleOldest]
go_spec SortPeopleOldest.correct

theorem SortPeopleReverse.correct : SortPeopleReverse.spec := by
  intro people
  go_verify [SortPeopleReverse]
go_spec SortPeopleReverse.correct

theorem SortIntSlice.correct : SortIntSlice.spec := by
  intro a
  go_verify [SortIntSlice]
go_spec SortIntSlice.correct

theorem SortIntSliceDesc.correct : SortIntSliceDesc.spec := by
  intro a
  go_verify [SortIntSliceDesc]
go_spec SortIntSliceDesc.correct

theorem SortStringSlice.correct : SortStringSlice.spec := by
  intro names
  vcgen [SortStringSlice]
  all_goals go_auto
  -- The order of strings: not names[q] < names[p] is names[p] <= names[q].
  go_norm
  rename_i p q hpq h _
  exact (Go2Lean.GoOrdered.not_lt_iff_le _ _).1 (h.2.2 p q hpq)
go_spec SortStringSlice.correct

theorem PeopleSorted.correct : PeopleSorted.spec := by
  intro people
  go_verify [PeopleSorted]
go_spec PeopleSorted.correct

theorem IntsSortedDesc.correct : IntsSortedDesc.spec := by
  intro a
  go_verify [IntsSortedDesc]
go_spec IntsSortedDesc.correct

theorem byAge.Len.correct : byAge.Len.spec := by
  intro a
  go_verify [byAge.Len]
go_spec byAge.Len.correct

theorem byAge.Swap.correct : byAge.Swap.spec := by
  intro a i j
  go_verify [byAge.Swap]
go_spec byAge.Swap.correct

theorem byAge.Less.correct : byAge.Less.spec := by
  intro a i j
  go_verify [byAge.Less]
go_spec byAge.Less.correct

theorem byOldest.Len.correct : byOldest.Len.spec := by
  intro a
  go_verify [byOldest.Len]
go_spec byOldest.Len.correct

theorem byOldest.Swap.correct : byOldest.Swap.spec := by
  intro a i j
  go_verify [byOldest.Swap]
go_spec byOldest.Swap.correct

theorem byOldest.Less.correct : byOldest.Less.spec := by
  intro a i j
  go_verify [byOldest.Less]
go_spec byOldest.Less.correct

theorem Oldest.correct : Oldest.spec := by
  intro people
  go_verify [Oldest]
go_spec Oldest.correct

theorem Youngest.correct : Youngest.spec := by
  intro people
  go_verify [Youngest]
go_spec Youngest.correct

theorem IsSortedDesc.correct : IsSortedDesc.spec := by
  intro a
  go_verify [IsSortedDesc]
go_spec IsSortedDesc.correct

theorem HasAges.correct : HasAges.spec := by
  intro people ages
  go_verify [HasAges]
go_spec HasAges.correct

theorem CompareAges.correct : CompareAges.spec := by
  intro a b
  go_verify [CompareAges]
go_spec CompareAges.correct

/-- Two people of the same age: `slices.CompactFunc` keeps one. -/
theorem onePerAge_two (s t : Slice Person) (hsz : (s.data.size : Int) = 2)
    (hage : s.data[Int.toNat 0]!.Age.toInt = s.data[Int.toNat 1]!.Age.toInt)
    (h : t.data.toList = match s.data.toList with
      | [] => []
      | x :: xs => x :: Std.compactFuncList (fun a b => decide (a.Age.toInt = b.Age.toInt)) x xs) :
    (t.data.size : Int) = 1 := by
  have hl : s.data.toList.length = 2 := by simp; omega
  obtain ⟨x, y, hxy⟩ : ∃ x y, s.data.toList = [x, y] := by
    match hh : s.data.toList, hl with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  have hd : s.data = #[x, y] := Array.toList_inj.1 (by simpa using hxy)
  rw [hd] at hage
  simp at hage
  rw [hxy] at h
  simp only [Std.compactFuncList, hage, decide_true, ite_true] at h
  have := congrArg List.length h
  simp at this
  omega
theorem OnePerAge.correct : OnePerAge.spec := by
  intro people
  vcgen [OnePerAge]
  all_goals (try go_nodeep go_fn_inst)
  -- Two people of the same age give one.
  case vc6 =>
    go_norm
    obtain ⟨hsz, hage⟩ := ‹(_ : Int) = 2 ∧ _›
    exact onePerAge_two _ _ hsz hage (by grind)
  go_vcs
go_spec OnePerAge.correct

set_option maxHeartbeats 1000000 in
theorem FindAge.correct : FindAge.spec := by
  intro people age
  go_verify [FindAge]
go_spec FindAge.correct

theorem AgesSorted.correct : AgesSorted.spec := by
  intro people
  go_verify [AgesSorted]
go_spec AgesSorted.correct

/-- `cmp.Compare(x, a[k])` for an index in range. -/
theorem FindAt.cmp (a : Slice Int64) (x : Int64) (k : Int) (h0 : 0 ≤ k) (h1 : k < a.size) :
    GoM.valueD (a.get (Int64.ofInt k) >>= Std.cmpCompare x) 0 = Std.compare x (a.at! k.toNat) := by
  rw [Std.slice_get_ofInt a k h0 h1]; rfl

/-- The same for an index that is an `int`. -/
theorem FindAt.cmp_int (a : Slice Int64) (x r : Int64) (h0 : 0 ≤ r.toInt) (h1 : r.toInt < a.size) :
    GoM.valueD (a.get r >>= Std.cmpCompare x) 0 = Std.compare x (a.at! r.toInt.toNat) := by
  have := FindAt.cmp a x r.toInt h0 h1
  rwa [Int64.ofInt_toInt] at this

/-- The calls are 0 or less and then more than 0, because a is sorted. -/
theorem FindAt.mono (a : Slice Int64) (x : Int64)
    (hs : ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < a.data.size →
      a.data[p.toNat]!.toInt ≤ a.data[q.toNat]!.toInt) (k1 k2 : Int) (a1 : 0 ≤ k1) (a2 : k1 ≤ k2)
    (a3 : k2 < (a.size : Int)) (hv : (GoM.valueD (a.get (Int64.ofInt k1) >>= Std.cmpCompare x) 0).toInt ≤ 0) :
    (GoM.valueD (a.get (Int64.ofInt k2) >>= Std.cmpCompare x) 0).toInt ≤ 0 := by
  have hsz : (a.size : Int) = a.data.size := rfl
  have hle : ∀ y z : Int64, (Std.compare y z).toInt ≤ 0 ↔ ¬ z < y := fun y z => by
    rw [← Std.compare_gt_iff, Int.not_lt]
  rw [FindAt.cmp a x k1 a1 (by omega), hle] at hv
  rw [FindAt.cmp a x k2 (by omega) a3, hle]
  have := hs k1 k2 ⟨⟨a1, a2⟩, by omega⟩
  simp only [Int64.lt_iff_toInt_lt, Slice.at!] at hv ⊢
  omega

theorem FindAt.correct : FindAt.spec := by
  intro a x
  vcgen [FindAt]
  all_goals (try simp only [Slice.toInt_len] at *)
  -- cmp.Compare(x, a[i]) does not panic for an index in range.
  case vc1 =>
    rw [Std.slice_get_ofInt a _ ‹_› ‹_›]
    exact ⟨_, rfl⟩
  case vc2 | vc3 =>
    simp only [Go2Lean.natCast_eq_cast, Slice.size] at *
    omega
  -- The result b: a[r] is x.
  case vc4 =>
    rename_i hs r b hpost
    have hsz : (a.size : Int) = a.data.size := rfl
    obtain ⟨h1, _, _, h4, _⟩ := hpost
    rw [h4]
    constructor
    · rintro ⟨hlt, hc⟩
      rw [FindAt.cmp_int a x r h1 hlt, Std.compare_eq_zero_iff] at hc
      exact ⟨by omega, by simp only [Slice.at!] at hc; rw [← hc]⟩
    · rintro ⟨hlt, hc⟩
      refine ⟨by omega, ?_⟩
      rw [FindAt.cmp_int a x r h1 (by omega), Std.compare_eq_zero_iff]
      simp only [Slice.at!]
      exact (Int64.toInt_inj.1 hc).symm
  -- The elements before r are less than x.
  case vc5 =>
    rename_i hs r b k hk hpost
    have hsz : (a.size : Int) = a.data.size := rfl
    obtain ⟨_, h2, _, _, h5⟩ := hpost
    have := (h5 (FindAt.mono a x hs)).1 k hk.1 hk.2
    rw [FindAt.cmp a x k hk.1 (by omega), Std.compare_gt_iff] at this
    simpa [Int64.lt_iff_toInt_lt, Slice.at!] using this
go_spec FindAt.correct

theorem SortByQuotient.correct : SortByQuotient.spec := by
  intro a
  unfold SortByQuotient
  -- A name for the less function: the proof needs nothing about it.
  generalize hl : (fun (x : Int64) (y : Int64) =>
    (do return decide ((← goDiv (10 : Int64) (x - y)) < 0) : GoM Bool)) = lt
  cases h : Std.sortSlice a lt with
  | error e =>
    simp only [h]
    exact (by vcgen : ⦃ True ⦄ (throw e : GoM (Slice Int64)) ⦃ _; fun _ => True ⦄)
  | ok r =>
    have hp := (Std.sortSlice_perm_of_return h).length_eq
    have hs : r.data.size = a.data.size := by simpa using hp
    simp only [h]
    have ht : ⦃ True ⦄ (pure r : GoM (Slice Int64))
        ⦃ fun a' => (a'.size : Int) = (a.size : Int); fun _ => True ⦄ := by
      vcgen
      show (r.data.size : Int) = (a.data.size : Int)
      rw [hs]
    exact ht
go_spec SortByQuotient.correct

end examples.funcs
