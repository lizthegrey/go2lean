/-
Proofs of the contracts of package semver, and the headline theorems of the
go2lean corpus (`corpus/blang-semver`): `Parse.correct`, `compare_refl`,
`compare_antisymm`, `compare_trans` and `compare_eq_zero`.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import semver_gen

open Go2Lean Std.WP

namespace semver

/-! ## `Parse`

The specs of the library say a lot about each result, and `Parse` needs only
the sizes. The specs here are weaker, so that the proof of `Parse` is fast. -/

/-- `SplitN` with a limit gives at most that many parts, so it cannot panic. -/
theorem splitN_spec (s sep : GoString) (n : GoInt) :
    ⦃ 0 < n.toInt ∧ sep.size ≠ 0 ⦄ Std.stringsSplitN s sep n
    ⦃ fun r => 1 ≤ r.size ∧ (r.size : Int) ≤ n.toInt ⦄ := by
  apply Std.triple_of
  intro ⟨hn, hs⟩
  obtain ⟨-, hpos, -, -⟩ := Strings.splitN_spec s sep n.toInt
  have h := hpos hn hs
  have hb := n.toInt_lt
  have hl : (Strings.splitN s sep n.toInt).length < 2 ^ 63 := by omega
  refine ⟨_, by unfold Std.stringsSplitN; rw [dite_eq_left hl], ?_⟩
  simp only [Slice.size_eq, List.size_toArray]
  exact h

theorem containsOnly.correct : containsOnly.spec := by
  intro s set'
  have h : ∀ r : Int32, GoM.Returns (do return !(← Std.stringsContainsRune set' r)) := fun r => ⟨_, rfl⟩
  vcgen [containsOnly]
  exact h _
go_spec containsOnly.correct

theorem hasLeadingZeroes.correct : hasLeadingZeroes.spec := by
  intro s
  go_verify [hasLeadingZeroes]
go_spec hasLeadingZeroes.correct

theorem NewPRVersion.correct : NewPRVersion.spec := by
  intro s
  go_verify [NewPRVersion]
go_spec NewPRVersion.correct

theorem parseUint_any (s : GoString) (b n : GoInt) :
    ⦃ True ⦄ Std.strconvParseUint s b n ⦃ fun _ => True ⦄ := by
  apply Std.triple_of; exact fun _ => ⟨_, rfl, trivial⟩

theorem indexRune_bounds (s : GoString) (r : Int32) :
    ⦃ True ⦄ Std.stringsIndexRune s r
    ⦃ fun x => -1 ≤ x.toInt ∧ x.toInt < (s.data.size : Int) ∧ (x + 1).toInt = x.toInt + 1 ⦄ := by
  apply Std.triple_of; intro _
  obtain ⟨h1, h2⟩ := Strings.indexRuneGo_bounds s r
  refine ⟨_, rfl, h1, h2, ?_⟩
  have h3 : (s.data.size : Int) < 2 ^ 63 := by have := s.size_lt; omega
  have h2 : (Strings.indexRuneGo s r).toInt < (s.data.size : Int) := h2
  rw [Int64.toInt_add, show (1 : Int64).toInt = 1 from rfl]
  apply Int.bmod_eq_of_le <;> omega

theorem split_any (s sep : GoString) :
    ⦃ s.data.size + 1 < 2 ^ 63 ⦄ Std.stringsSplit s sep ⦃ fun _ => True ⦄ := by
  apply Std.triple_of; intro h
  obtain ⟨r, hr, -⟩ := GoM.ok_of_triple (Std.stringsSplit_spec s sep) h
  exact ⟨r, hr, trivial⟩

theorem slice_size (s : GoString) (i j : GoInt) :
    ⦃ 0 ≤ i.toInt ∧ i.toInt ≤ j.toInt ∧ j.toInt ≤ (s.data.size : Int) ⦄ s.slice i j
    ⦃ fun r => (r.data.size : Int) = j.toInt - i.toInt ∧ (s.data.size : Int) < 2 ^ 63 ⦄ := by
  apply Std.triple_of; intro h
  obtain ⟨r, hr, h'⟩ := GoM.ok_of_triple (GoString.slice_spec s i j) (by go_norm; omega)
  have hs := s.size_lt
  have e : (r.data.size : Int) = j.toInt - i.toInt := h'.1
  exact ⟨r, hr, e, by omega⟩

-- A large function: about 200 conditions, so more time than the default.
set_option maxHeartbeats 4000000 in
/-- `Parse` does not panic on any string, and it ends. -/
theorem Parse.correct : Parse.spec := by
  intro s
  vcgen [Parse, splitN_spec, parseUint_any, indexRune_bounds, split_any,
    slice_size,
    -Std.stringsSplitN_spec, -Std.strconvParseUint_spec,
    -Std.stringsIndexRune_spec, -Std.stringsSplit_spec, -GoString.slice_spec]
  all_goals go_zeta
  all_goals try (go_norm <;> omega)
  all_goals try (go_norm <;> go_nowrap <;> omega)
  all_goals try (go_norm <;> go_ret <;> go_nowrap <;> omega)
  all_goals try (go_norm; simp_all; done)
go_spec Parse.correct

/-! ## `Compare`

`verCmp` is what `Version.Compare` returns, as a function with no loop
(`Version.Compare_eq`). -/

/-- The result of `PRVersion.Compare`. -/
def prCmp (a b : PRVersion) : Int64 :=
  match a.IsNum, b.IsNum with
  | true, false => -1
  | false, true => 1
  | true, true => if a.VersionNum = b.VersionNum then 0 else if b.VersionNum < a.VersionNum then 1 else -1
  | false, false => if a.VersionStr = b.VersionStr then 0 else if b.VersionStr < a.VersionStr then 1 else -1

/-- The result of the loop of `Version.Compare` over the identifiers. -/
def preCmp : List PRVersion → List PRVersion → Int64
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs => if prCmp a b = 0 then preCmp as bs else prCmp a b

/-- The result of `Version.Compare`. -/
def verCmp (v o : Version) : Int64 :=
  if v.Major ≠ o.Major then (if o.Major < v.Major then 1 else -1)
  else if v.Minor ≠ o.Minor then (if o.Minor < v.Minor then 1 else -1)
  else if v.Patch ≠ o.Patch then (if o.Patch < v.Patch then 1 else -1)
  else if v.Pre.data.size = 0 then (if o.Pre.data.size = 0 then 0 else 1)
  else if o.Pre.data.size = 0 then -1
  else preCmp v.Pre.data.toList o.Pre.data.toList

theorem prCmp_range (a b : PRVersion) : prCmp a b = -1 ∨ prCmp a b = 0 ∨ prCmp a b = 1 := by
  unfold prCmp; split <;> (try split) <;> (try split) <;> simp

theorem PRVersion.Compare_eq (a b : PRVersion) : PRVersion.Compare a b = pure (prCmp a b) := by
  unfold PRVersion.Compare prCmp
  cases a.IsNum <;> cases b.IsNum <;> simp <;> (repeat' split) <;> simp_all

/-- The invariant of a loop is an annotation: another one gives the same
program. -/
theorem inv_swap {β : Type} (l : Lean.Loop) (init : β) (f : Unit → β → GoM (ForInStep β))
    (I J : Bool → β → Prop) (m : β → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk J) m := rfl

theorem spec_eq (a b : PRVersion) : ⦃ True ⦄ PRVersion.Compare a b ⦃ fun r => r = prCmp a b ⦄ := by
  rw [PRVersion.Compare_eq]; vcgen

theorem drop_step {l : Array PRVersion} {i : Nat} (h : i < l.size) :
    l.toList.drop i = l[i]! :: l.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp [h]

theorem preCmp_nil_left (l : List PRVersion) : preCmp [] l = if l = [] then 0 else -1 := by
  cases l <;> simp [preCmp]

theorem preCmp_nil_right (l : List PRVersion) : preCmp l [] = if l = [] then 0 else 1 := by
  cases l <;> simp [preCmp]

/-- `verCmp` after three equal numbers. -/
theorem verCmp_pre {v o : Version} (h1 : v.Major = o.Major) (h2 : v.Minor = o.Minor)
    (h3 : v.Patch = o.Patch) :
    verCmp v o = if v.Pre.data.size = 0 then (if o.Pre.data.size = 0 then 0 else 1)
      else if o.Pre.data.size = 0 then -1 else preCmp v.Pre.data.toList o.Pre.data.toList := by
  simp only [verCmp, h1, h2, h3, ne_eq, not_true_eq_false, ite_false]

theorem preCmp_step {a b : Array PRVersion} {i : Nat} (ha : i < a.size) (hb : i < b.size) :
    preCmp (a.toList.drop i) (b.toList.drop i) =
      if prCmp a[i]! b[i]! = 0 then preCmp (a.toList.drop (i + 1)) (b.toList.drop (i + 1))
      else prCmp a[i]! b[i]! := by
  rw [drop_step ha, drop_step hb, preCmp]

theorem preCmp_end {a b : Array PRVersion} {i : Nat} (ha : i ≤ a.size) (hb : i ≤ b.size)
    (h : ¬ (i < a.size ∧ i < b.size)) :
    preCmp (a.toList.drop i) (b.toList.drop i) =
      if i = a.size then (if i = b.size then 0 else -1) else 1 := by
  by_cases h1 : i = a.size
  · have : a.toList.drop i = [] := by simp [h1]
    rw [this, preCmp_nil_left]
    simp only [List.drop_eq_nil_iff, Array.length_toList, h1, ite_true]
    split <;> split <;> first | rfl | omega
  · have : b.toList.drop i = [] := by simp; omega
    rw [this, preCmp_nil_right]
    simp only [List.drop_eq_nil_iff, Array.length_toList, h1, ite_false]
    split <;> first | rfl | omega

/-- What the loop of `Compare` has found when it has compared `i` identifiers
and returned nothing. -/
def Inv (a b : Array PRVersion) (i : Int64) : Prop :=
  0 ≤ i.toInt ∧ i.toInt ≤ (a.size : Int) ∧ i.toInt ≤ (b.size : Int) ∧
    preCmp (a.toList.drop i.toInt.toNat) (b.toList.drop i.toInt.toNat) = preCmp a.toList b.toList

theorem Inv.zero (a b : Array PRVersion) : Inv a b 0 := by
  have : (0 : Int64).toInt = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [this] <;> first | omega | simp

theorem Inv.done {a b : Array PRVersion} {i : Int64} (h : Inv a b i)
    (hd : ¬ (i.toInt < (a.size : Int) ∧ i.toInt < (b.size : Int))) :
    preCmp a.toList b.toList =
      if i.toInt = (a.size : Int) then (if i.toInt = (b.size : Int) then 0 else -1) else 1 := by
  obtain ⟨h0, ha, hb, he⟩ := h
  rw [← he, preCmp_end (by omega) (by omega) (by omega)]
  repeat' split
  all_goals first | rfl | omega

theorem Inv.step {a b : Array PRVersion} {i : Int64} (ha : a.size < 2 ^ 63) (h : Inv a b i)
    (hi : i.toInt < (a.size : Int) ∧ i.toInt < (b.size : Int))
    (hc : prCmp a[i.toInt.toNat]! b[i.toInt.toNat]! = 0) :
    (i + 1).toInt = i.toInt + 1 ∧ Inv a b (i + 1) := by
  obtain ⟨h0, h1, h2, he⟩ := h
  have hs : (i + 1).toInt = i.toInt + 1 := by
    rw [Int64.toInt_add]
    have : (1 : Int64).toInt = 1 := rfl
    rw [this]; apply Int.bmod_eq_of_le <;> omega
  refine ⟨hs, by omega, by omega, by omega, ?_⟩
  rw [preCmp_step (by omega) (by omega), ite_eq_left hc] at he
  rw [hs, ← he, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega]

theorem Inv.found {a b : Array PRVersion} {i : Int64} (h : Inv a b i)
    (hi : i.toInt < (a.size : Int) ∧ i.toInt < (b.size : Int))
    (hc : ¬ prCmp a[i.toInt.toNat]! b[i.toInt.toNat]! = 0) :
    preCmp a.toList b.toList = prCmp a[i.toInt.toNat]! b[i.toInt.toNat]! := by
  obtain ⟨h0, h1, h2, he⟩ := h
  rw [← he, preCmp_step (by omega) (by omega), ite_eq_right hc]

theorem len_eq {α : Type} (s : Slice α) : s.len.toInt = (s.data.size : Int) := by go_norm

theorem len_eq_zero_iff {α : Type} (s : Slice α) : s.len = 0 ↔ s.data.size = 0 := by
  rw [← Int64.toInt_inj, len_eq]
  exact Int.natCast_eq_zero

theorem eq_len_iff {α : Type} (i : Int64) (s : Slice α) : i = s.len ↔ i.toInt = (s.data.size : Int) := by
  rw [← Int64.toInt_inj, len_eq]

theorem Version.Compare_spec (v o : Version) :
    ⦃ True ⦄ Version.Compare v o ⦃ fun r => r = verCmp v o ⦄ := by
  unfold Version.Compare
  simp only [inv_swap _ _ _ _ (fun done (s : Option Int64 × Int64) =>
      (s.1 = none → Inv v.Pre.data o.Pre.data s.2 ∧ (done = true → ¬ (s.2 < v.Pre.len ∧ s.2 < o.Pre.len))) ∧
      (s.1 ≠ none → done = true ∧ s.1 = some (preCmp v.Pre.data.toList o.Pre.data.toList)))]
  vcgen [spec_eq]
  all_goals try (simp only [verCmp]; simp_all; done)
  all_goals simp only [Decidable.not_not] at *
  all_goals try rw [verCmp_pre ‹_› ‹_› ‹_›]
  all_goals clear ‹v.Major = o.Major› ‹v.Minor = o.Minor› ‹v.Patch = o.Patch›
  all_goals simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure,
    Lean.Order.CompleteLattice.ofProp_prop_eq,
    Int64.lt_iff_toInt_lt, len_eq, eq_len_iff, len_eq_zero_iff,
    show (0 : Int64).toInt = 0 from rfl] at *
  -- Before the loop: a version with no identifiers.
  case vc7 | vc8 | vc9 => (repeat' split) <;> first | rfl | omega
  case vc10 => exact Inv.zero _ _
  -- After the loop: it returned a result, or one list has ended.
  case vc11 =>
    rename_i hr _ _ _ inv
    have := (inv.2 (by simp [hr])).2
    rw [hr, Option.some.injEq] at this
    rw [ite_eq_right (by omega), ite_eq_right (by omega), this]
  case vc12 =>
    rename_i hr _ _ _ _ inv
    obtain ⟨h, hd⟩ := inv.1 hr
    rw [ite_eq_right (by omega), ite_eq_right (by omega), h.done (hd trivial)]
    repeat' split
    all_goals first | rfl | omega
  case vc13 | vc14 =>
    rename_i hr _ _ _ h1 h2 inv
    obtain ⟨h, hd⟩ := inv.1 hr
    have h3 := h.2.1
    have h4 := h.2.2.1
    rw [ite_eq_right (by omega), ite_eq_right (by omega), h.done (hd trivial)]
    repeat' split
    all_goals first | rfl | omega
  -- One turn of the loop.
  all_goals
    rename_i inv hi
    obtain ⟨hm, h1, h2⟩ := inv
    have hret := Decidable.byContradiction (fun h => absurd (h2 h).1 (by decide))
    have h := (h1 hret).1
  case vc15 | vc17 => exact h.1
  case vc16 => exact hi.1
  case vc18 => exact hi.2
  case vc29 => exact h
  case vc30 => exact hi
  case vc19 =>
    have := (h.step v.Pre.size_lt hi ‹_›).1
    have := h.1
    change ((v.Pre.data.size : Int) - _).toNat = _ at hm
    change ((v.Pre.data.size : Int) - _).toNat < _
    omega
  case vc20 => exact (h.step v.Pre.size_lt hi ‹_›).2
  case vc21 | vc22 => exact absurd hret ‹_›
  all_goals first
    | contradiction
    | (rw [h.found hi ‹_›]
       first
         | exact (congrArg some ‹_›).symm
         | exact congrArg some (((prCmp_range _ _).resolve_right (by simp only [not_or]; exact ⟨‹_›, ‹_›⟩)).symm))

/-! ## The order laws -/

/-- `c` is a comparison function of a total preorder: it gives -1, 0 or 1, the
sign changes when the arguments change places, and "not greater" is
transitive. -/
structure IsCmp {α : Type} (c : α → α → Int64) : Prop where
  range : ∀ x y, c x y = -1 ∨ c x y = 0 ∨ c x y = 1
  neg : ∀ x y, c y x = -c x y
  trans : ∀ x y z, c x y ≠ 1 → c y z ≠ 1 → c x z ≠ 1

theorem IsCmp.refl {α : Type} {c : α → α → Int64} (h : IsCmp c) (x : α) : c x x = 0 := by
  have h1 := h.neg x x
  rcases h.range x x with h2 | h2 | h2 <;> rw [h2] at h1 ⊢ <;> revert h1 <;> decide

/-- Equal arguments compare the same with a third one. -/
theorem IsCmp.congr {α : Type} {c : α → α → Int64} (h : IsCmp c) {x y : α} (hxy : c x y = 0)
    (z : α) : c x z = c y z ∧ c z x = c z y := by
  have hyx : c y x = 0 := by rw [h.neg x y, hxy]; decide
  have t1 := h.trans x y z
  have t2 := h.trans y x z
  have t3 := h.trans z x y
  have t4 := h.trans z y x
  have n1 := h.neg x z
  have n2 := h.neg y z
  rw [hxy] at t1 t3
  rw [hyx] at t2 t4
  rw [n1] at t3 t4 ⊢
  rw [n2] at t3 t4 ⊢
  revert t1 t2 t3 t4
  rcases h.range x z with h1 | h1 | h1 <;> rcases h.range y z with h2 | h2 | h2 <;>
    rw [h1, h2] <;> simp

/-- One step of a comparison of two lists, or of two fields: `u`, `v` and `w`
are the results of the rest. -/
theorem IsCmp.step {α : Type} {c : α → α → Int64} (hc : IsCmp c) {x y z : α} {u v w : Int64}
    (h : u ≠ 1 → v ≠ 1 → w ≠ 1) :
    (if c x y = 0 then u else c x y) ≠ 1 → (if c y z = 0 then v else c y z) ≠ 1 →
      (if c x z = 0 then w else c x z) ≠ 1 := by
  by_cases h1 : c x y = 0
  · rw [(hc.congr h1 z).1]
    by_cases h2 : c y z = 0
    · simpa only [h1, h2, ite_true] using h
    · simp only [h1, h2, ite_true, ite_false]; exact fun _ h => h
  · by_cases h2 : c y z = 0
    · rw [← (hc.congr h2 x).2]
      simp only [h1, h2, ite_true, ite_false]; exact fun h _ => h
    · have h3 : c x y ≠ 1 → c y z ≠ 1 → c x z ≠ 0 := fun h h' h'' => by
        have e := (hc.congr h'' y).1
        have n := hc.neg y z
        have r' := hc.range y z
        rw [e, n] at h h1
        revert h h1 h' h2
        rcases r' with r' | r' | r' <;> rw [r'] <;> decide
      have h4 := hc.trans x y z
      simp only [h1, h2, ite_false]
      intro a b
      rw [ite_eq_right (h3 a b)]; exact h4 a b

/-- Compare with `c`, and with `d` when `c` gives 0. -/
def lex {α : Type} (c d : α → α → Int64) (x y : α) : Int64 :=
  if c x y = 0 then d x y else c x y

theorem IsCmp.lex {α : Type} {c d : α → α → Int64} (hc : IsCmp c) (hd : IsCmp d) :
    IsCmp (lex c d) where
  range x y := by
    unfold semver.lex; split
    · exact hd.range x y
    · exact hc.range x y
  neg x y := by
    unfold semver.lex
    rw [hc.neg x y, hd.neg x y]
    rcases hc.range x y with h | h | h <;> simp [h]
  trans x y z := hc.step (hd.trans x y z)

/-- Compare a key. -/
theorem IsCmp.on {α β : Type} {c : β → β → Int64} (h : IsCmp c) (f : α → β) :
    IsCmp (fun x y => c (f x) (f y)) :=
  ⟨fun _ _ => h.range _ _, fun _ _ => h.neg _ _, fun _ _ _ => h.trans _ _ _⟩

/-- The comparison of a strict total order. -/
def ltCmp {α : Type} [DecidableEq α] [LT α] [DecidableLT α] (x y : α) : Int64 :=
  if x = y then 0 else if y < x then 1 else -1

theorem isCmp_ltCmp {α : Type} [DecidableEq α] [LT α] [DecidableLT α]
    (irr : ∀ x : α, ¬ x < x) (tr : ∀ x y z : α, x < y → y < z → x < z)
    (tot : ∀ x y : α, ¬ x < y → ¬ y < x → x = y) : IsCmp (ltCmp (α := α)) where
  range x y := by unfold ltCmp; split <;> (try split) <;> simp
  neg x y := by
    unfold ltCmp
    by_cases h : x = y
    · subst h; simp
    · have h' : ¬ y = x := fun e => h e.symm
      simp only [h, h', ite_false]
      by_cases a : x < y <;> by_cases b : y < x <;> simp only [a, b, ite_true, ite_false]
      all_goals first
        | decide
        | exact absurd (tr _ _ _ a b) (irr _)
        | exact absurd (tot _ _ a b) h
  trans x y z := by
    have key : ∀ a b : α, ltCmp a b ≠ 1 ↔ ¬ b < a := fun a b => by
      unfold ltCmp
      by_cases h : a = b
      · subst h; simp [irr]
      · by_cases h' : b < a <;> simp [h, h']
    rw [key, key, key]
    intro h1 h2 h3
    by_cases h : x = y
    · subst h; exact h2 h3
    · have : x < y := Decidable.byContradiction fun n => h (tot _ _ n h1)
      exact h2 (tr _ _ _ h3 this)

theorem isCmp_uint : IsCmp (ltCmp (α := UInt64)) := by
  refine isCmp_ltCmp (fun x => ?_) (fun x y z => ?_) (fun x y => ?_) <;>
    simp only [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] <;> omega

theorem isCmp_string : IsCmp (ltCmp (α := GoString)) :=
  isCmp_ltCmp (fun x => List.lt_irrefl (α := UInt8) x.data.toList)
    (fun _ _ _ h h' => List.lt_trans (α := UInt8) h h')
    (fun x y h h' => GoString.ext'
      (List.le_antisymm (α := UInt8) (as := x.data.toList) (bs := y.data.toList) h' h))

/-- `false` is greater than `true`: the order of "is a number", and of "has
identifiers". -/
def boolCmp (x y : Bool) : Int64 :=
  match x, y with
  | true, false => -1
  | false, true => 1
  | _, _ => 0

theorem isCmp_bool : IsCmp boolCmp := by
  constructor <;> decide

/-- `PRVersion.Compare`: numbers first, then the number or the text. -/
theorem prCmp_eq : prCmp = lex (fun a b => boolCmp a.IsNum b.IsNum)
    (lex (fun a b => ltCmp (if a.IsNum then a.VersionNum else 0) (if b.IsNum then b.VersionNum else 0))
      (fun a b => ltCmp (if a.IsNum then default else a.VersionStr)
        (if b.IsNum then default else b.VersionStr))) := by
  funext ⟨as, an, ai⟩ ⟨bs, bn, bi⟩
  cases ai <;> cases bi <;> simp [prCmp, lex, boolCmp, ltCmp]

theorem isCmp_prCmp : IsCmp prCmp := by
  rw [prCmp_eq]
  exact (isCmp_bool.on _).lex ((isCmp_uint.on _).lex (isCmp_string.on _))

theorem isCmp_preCmp : IsCmp preCmp where
  range x := by
    induction x with
    | nil => intro y; cases y <;> simp [preCmp]
    | cons a as ih =>
      intro y
      cases y with
      | nil => simp [preCmp]
      | cons b bs =>
        unfold preCmp; split
        · exact ih bs
        · exact prCmp_range a b
  neg x := by
    induction x with
    | nil => intro y; cases y <;> simp [preCmp]
    | cons a as ih =>
      intro y
      cases y with
      | nil => simp [preCmp]
      | cons b bs =>
        have := isCmp_prCmp.neg a b
        unfold preCmp; rw [this, ih bs]
        rcases prCmp_range a b with h | h | h <;> simp [h]
  trans x := by
    induction x with
    | nil => intro y z; cases y <;> cases z <;> simp [preCmp]
    | cons a as ih =>
      intro y z
      cases y with
      | nil => simp [preCmp]
      | cons b bs =>
        cases z with
        | nil => simp [preCmp]
        | cons c cs => exact isCmp_prCmp.step (ih bs cs)

theorem verCmp_eq : verCmp = lex (fun a b => ltCmp a.Major b.Major)
    (lex (fun a b => ltCmp a.Minor b.Minor) (lex (fun a b => ltCmp a.Patch b.Patch)
      (lex (fun a b => boolCmp (a.Pre.data.size ≠ 0) (b.Pre.data.size ≠ 0))
        (fun a b => preCmp a.Pre.data.toList b.Pre.data.toList)))) := by
  have key : ∀ (x y : UInt64) (r : Int64), (if ltCmp x y = 0 then r else ltCmp x y) =
      if x ≠ y then (if y < x then 1 else -1) else r := fun x y r => by
    unfold ltCmp
    by_cases h : x = y
    · simp [h]
    · by_cases h' : y < x <;> simp [h, h']
  have pre : ∀ (x y : Array PRVersion),
      (if boolCmp (x.size ≠ 0) (y.size ≠ 0) = 0 then preCmp x.toList y.toList
        else boolCmp (x.size ≠ 0) (y.size ≠ 0)) =
      if x.size = 0 then (if y.size = 0 then 0 else 1) else if y.size = 0 then -1
        else preCmp x.toList y.toList := fun x y => by
    by_cases h1 : x.size = 0 <;> by_cases h2 : y.size = 0
    · rw [Array.eq_empty_of_size_eq_zero h1, Array.eq_empty_of_size_eq_zero h2]; rfl
    all_goals simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, decide_true,
      decide_false, boolCmp, ite_true, ite_false]
    all_goals rfl
  funext a b
  simp only [verCmp, lex, key, pre]

theorem isCmp_verCmp : IsCmp verCmp := by
  rw [verCmp_eq]
  exact (isCmp_uint.on Version.Major).lex ((isCmp_uint.on Version.Minor).lex
    ((isCmp_uint.on Version.Patch).lex
      ((isCmp_bool.on (fun v : Version => decide (v.Pre.data.size ≠ 0))).lex
        (isCmp_preCmp.on (fun v : Version => v.Pre.data.toList)))))

theorem Version.Compare_eq (v o : Version) : Version.Compare v o = pure (verCmp v o) := by
  obtain ⟨r, h, rfl⟩ := GoM.ok_of_triple (Version.Compare_spec v o) trivial
  exact h

/-! ## The headline theorems about `Compare` -/

/-- Reflexive: a version compares equal to itself. -/
theorem compare_refl (v : Version) : Version.Compare v v = pure 0 := by
  rw [Version.Compare_eq, isCmp_verCmp.refl]

/-- `Compare` returns -1, 0 or 1, and `o.Compare(v)` is `-v.Compare(o)`. With
`compare_trans`, this makes any two versions comparable. -/
theorem compare_antisymm (v o : Version) :
    ∃ r : Int64, (r = -1 ∨ r = 0 ∨ r = 1) ∧
      Version.Compare v o = pure r ∧ Version.Compare o v = pure (-r) :=
  ⟨verCmp v o, isCmp_verCmp.range v o, Version.Compare_eq v o, by
    rw [Version.Compare_eq, isCmp_verCmp.neg v o]⟩

theorem le_zero_iff {c : Version → Version → Int64} (h : IsCmp c) (a b : Version) :
    c a b ≤ 0 ↔ c a b ≠ 1 := by
  rcases h.range a b with e | e | e <;> rw [e] <;> decide

/-- Transitive: if `a.Compare(b) <= 0` and `b.Compare(c) <= 0`, then
`a.Compare(c) <= 0`. -/
theorem compare_trans (a b c : Version) (r s : Int64)
    (hab : Version.Compare a b = pure r) (hbc : Version.Compare b c = pure s)
    (hr : r ≤ 0) (hs : s ≤ 0) : ∃ t : Int64, Version.Compare a c = pure t ∧ t ≤ 0 := by
  rw [Version.Compare_eq] at hab hbc
  cases hab; cases hbc
  refine ⟨_, Version.Compare_eq a c, ?_⟩
  rw [le_zero_iff isCmp_verCmp] at hr hs ⊢
  exact isCmp_verCmp.trans a b c hr hs

/-- What `Compare` reads of an identifier: the number, or the text. -/
def prKey (p : PRVersion) : UInt64 ⊕ GoString :=
  if p.IsNum then .inl p.VersionNum else .inr p.VersionStr

theorem prCmp_zero (a b : PRVersion) : prCmp a b = 0 ↔ prKey a = prKey b := by
  obtain ⟨as, an, ai⟩ := a
  obtain ⟨bs, bn, bi⟩ := b
  cases ai <;> cases bi <;> simp only [prCmp, prKey] <;> (repeat' split) <;> simp_all

theorem preCmp_zero (x y : List PRVersion) : preCmp x y = 0 ↔ x.map prKey = y.map prKey := by
  induction x generalizing y with
  | nil => cases y <;> simp [preCmp]
  | cons a as ih =>
    cases y with
    | nil => simp [preCmp]
    | cons b bs =>
      unfold preCmp
      by_cases h : prCmp a b = 0
      · simp [h, ih, (prCmp_zero a b).mp h]
      · have := fun e => h ((prCmp_zero a b).mpr e)
        simp only [h, ite_false, List.map_cons, List.cons.injEq, false_iff]
        exact fun e => this e.1

/-- Exactly when the result is 0: the same three numbers, and the same
identifiers (`prKey`). Build metadata does not count. -/
theorem compare_eq_zero (v o : Version) :
    Version.Compare v o = pure 0 ↔
      v.Major = o.Major ∧ v.Minor = o.Minor ∧ v.Patch = o.Patch ∧
        v.Pre.data.toList.map prKey = o.Pre.data.toList.map prKey := by
  have e : (Version.Compare v o = pure 0) ↔ verCmp v o = 0 := by
    rw [Version.Compare_eq]
    exact ⟨fun h => Except.ok.inj h, fun h => by rw [h]⟩
  have hs := congrArg List.length (a₁ := v.Pre.data.toList.map prKey) (a₂ := o.Pre.data.toList.map prKey)
  simp only [List.length_map, Array.length_toList] at hs
  rw [e]
  by_cases h1 : v.Major = o.Major
  · by_cases h2 : v.Minor = o.Minor
    · by_cases h3 : v.Patch = o.Patch
      · rw [verCmp_pre h1 h2 h3, ← preCmp_zero]
        rw [← preCmp_zero] at hs
        simp only [h1, h2, h3, true_and]
        by_cases a : v.Pre.data.size = 0 <;> by_cases b : o.Pre.data.size = 0
        · rw [Array.eq_empty_of_size_eq_zero a, Array.eq_empty_of_size_eq_zero b]; decide
        · simp only [a, b, ite_true, ite_false]
          exact ⟨fun h => absurd h (by decide), fun h => absurd (hs h) (by omega)⟩
        · simp only [a, b, ite_true, ite_false]
          exact ⟨fun h => absurd h (by decide), fun h => absurd (hs h) (by omega)⟩
        · simp only [a, b, ite_false]
      · simp only [verCmp, h1, h2, h3, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
        split <;> simp
    · simp only [verCmp, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
      split <;> simp
  · simp only [verCmp, h1, ne_eq, not_false_eq_true, ite_true]
    split <;> simp

theorem PRVersion.Compare.correct : PRVersion.Compare.spec := by
  intro v o
  go_verify [PRVersion.Compare]
go_spec PRVersion.Compare.correct

/-- The contract: -1, 0 or 1. -/
theorem Version.Compare.correct : Version.Compare.spec := by
  intro v o
  apply Std.triple_of
  intro _
  refine ⟨_, Version.Compare_eq v o, ?_⟩
  rcases isCmp_verCmp.range v o with h | h | h <;> rw [h] <;> decide
go_spec Version.Compare.correct

/-! ## `Sort` -/

theorem Version.LT_eq (v o : Version) : Version.LT v o = pure (decide (verCmp v o = -1)) := by
  unfold Version.LT; rw [Version.Compare_eq]; rfl

theorem isSWO_LT : Go2Lean.Std.IsSWO (fun x y => Go2Lean.Std.ltb Version.LT x y = true) := by
  have h : ∀ x y, Go2Lean.Std.ltb Version.LT x y = true ↔ verCmp y x = 1 := fun x y => by
    unfold Go2Lean.Std.ltb
    rw [Version.LT_eq, GoM.valueD_pure, decide_eq_true_eq, isCmp_verCmp.neg x y]
    rcases isCmp_verCmp.range x y with e | e | e <;> rw [e] <;> decide
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · simp only [h]; rw [isCmp_verCmp.neg x y]
    rcases isCmp_verCmp.range x y with e | e | e <;> rw [e] <;> decide
  · simp only [h]; exact fun a b => isCmp_verCmp.trans x y z a b

/-- `Sort` puts the versions in order: none is less than one before it. The
order of versions that compare equal is not known. -/
theorem sort_sorted (versions : Slice Version) :
    ∃ r, «Sort» versions = pure r ∧ r.data.toList.Perm versions.data.toList ∧
      ∀ p q : Nat, p ≤ q → q < r.data.size →
        ∃ c : Int64, Version.Compare r.data[p]! r.data[q]! = pure c ∧ c ≤ 0 := by
  obtain ⟨r, hr, -, hp, hs⟩ := GoM.ok_of_triple (Std.sortSlice_spec versions Version.LT)
    (fun x _ y _ => ⟨_, Version.LT_eq x y⟩)
  refine ⟨r, by unfold «Sort»; simp only [bind_pure]; exact hr, hp, fun p q hpq hq => ?_⟩
  have h := hs isSWO_LT p q ⟨⟨by omega, by omega⟩, by exact_mod_cast hq⟩
  refine ⟨_, Version.Compare_eq _ _, (le_zero_iff isCmp_verCmp _ _).mpr ?_⟩
  unfold Go2Lean.Std.ltb at h
  rw [Version.LT_eq, GoM.valueD_pure, decide_eq_false_iff_not] at h
  simp only [Int.toNat_natCast] at h
  rw [isCmp_verCmp.neg r.data[q]! r.data[p]!]
  revert h
  show ¬ verCmp r.data[q]! r.data[p]! = -1 → _
  rcases isCmp_verCmp.range r.data[q]! r.data[p]! with e | e | e <;> rw [e] <;> decide

theorem «Sort».correct : «Sort».spec := by
  intro versions
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, -, hp, -⟩ := GoM.ok_of_triple (Std.sortSlice_spec versions Version.LT)
    (fun x _ y _ => ⟨_, Version.LT_eq x y⟩)
  exact ⟨r, by unfold «Sort»; simp only [bind_pure]; exact hr, hp⟩
go_spec «Sort».correct

/-! ## `ParseTolerant` -/

theorem trimSpace_le (s : GoString) :
    ⦃ True ⦄ Std.stringsTrimSpace s ⦃ fun r => r.data.size ≤ s.data.size ⦄ :=
  Std.triple_of fun _ => ⟨_, rfl, Strings.trimSpace_size s⟩

theorem trimPrefix_le (s p : GoString) :
    ⦃ True ⦄ Std.stringsTrimPrefix s p ⦃ fun r => r.data.size ≤ s.data.size ⦄ := by
  apply Std.triple_of; intro _
  obtain ⟨r, hr, -, h1, h2⟩ := GoM.ok_of_triple (Std.stringsTrimPrefix_spec s p) trivial
  refine ⟨r, hr, ?_⟩
  cases h : Strings.hasPrefix s p with
  | true =>
    have := congrArg List.length (h1 h)
    simp only [List.length_append, Array.length_toList] at this
    omega
  | false => rw [h2 h]; exact Nat.le_refl _

theorem trimLeft_le (s p : GoString) :
    ⦃ True ⦄ Std.stringsTrimLeft s p ⦃ fun r => r.data.size ≤ s.data.size ⦄ := by
  apply Std.triple_of; intro _
  obtain ⟨r, hr, -, -, h, -⟩ := GoM.ok_of_triple (Std.stringsTrimLeft_spec s p) trivial
  exact ⟨r, hr, h⟩

theorem containsAny_any (s p : GoString) :
    ⦃ True ⦄ Std.stringsContainsAny s p ⦃ fun _ => True ⦄ :=
  Std.triple_of fun _ => ⟨_, rfl, trivial⟩

theorem size_le_joinBytes (l : List GoString) (sep : GoString) :
    ∀ e ∈ l, e.data.size ≤ (Strings.joinBytes l sep).length := by
  intro e he
  rw [Strings.length_joinBytes]
  have : e.size ≤ Strings.sizes l := by
    unfold Strings.sizes
    induction l with
    | nil => cases he
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp he with h | h
      · subst h; omega
      · have := ih h; omega
  exact Nat.le_trans this (Nat.le_add_left _ _)

theorem splitN_parts (s sep : GoString) (n : GoInt) :
    ⦃ 0 < n.toInt ∧ sep.size ≠ 0 ⦄ Std.stringsSplitN s sep n
    ⦃ fun r => 1 ≤ r.data.size ∧ (r.data.size : Int) ≤ n.toInt ∧
        ∀ k : Nat, k < r.data.size → (r.data[k]!).data.size ≤ s.data.size ⦄ := by
  apply Std.triple_of
  intro ⟨hn, hs⟩
  obtain ⟨-, hpos, hj, -⟩ := Strings.splitN_spec s sep n.toInt
  have h := hpos hn hs
  have hb := n.toInt_lt
  have hl : (Strings.splitN s sep n.toInt).length < 2 ^ 63 := by omega
  refine ⟨_, by unfold Std.stringsSplitN; rw [dite_eq_left hl], ?_, ?_, fun k hk => ?_⟩
  · simpa using h.1
  · simpa using h.2
  · have hk' : k < (Strings.splitN s sep n.toInt).length := by simpa using hk
    have := size_le_joinBytes _ sep _ (List.getElem_mem hk')
    rw [hj (by omega) hs, Array.length_toList] at this
    show ((Strings.splitN s sep n.toInt).toArray[k]!).data.size ≤ _
    rw [getElem!_pos _ k (by simpa using hk')]
    simpa using this

theorem sizes_le (B : Nat) (l : List GoString) (h : ∀ e ∈ l, e.data.size ≤ B) :
    Strings.sizes l ≤ l.length * B := by
  induction l with
  | nil => simp [Strings.sizes]
  | cons a as ih =>
    have h1 := h a (by simp)
    have h2 := ih fun e he => h e (by simp [he])
    simp only [Strings.sizes, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at h2 ⊢
    show a.data.size + _ ≤ _
    omega

theorem join_small (l : Slice GoString) (sep : GoString) :
    ⦃ l.data.size ≤ 3 ∧ sep.data.size = 1 ∧
        ∀ k : Nat, k < l.data.size → (l.data[k]!).data.size ≤ 1152921504606846977 ⦄
    Std.stringsJoin l sep ⦃ fun _ => True ⦄ := by
  apply Std.triple_of
  intro ⟨h1, h2, h3⟩
  have h := sizes_le 1152921504606846977 l.data.toList fun e he => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hk' : k < l.data.size := by simpa using hk
    have := h3 k hk'
    rw [getElem!_pos l.data k hk'] at this
    simpa using this
  rw [Array.length_toList] at h
  obtain ⟨r, hr, -⟩ := GoM.ok_of_triple (Std.stringsJoin_spec l sep) (by
    show (sep.data.size + 1) * l.data.size + _ < 2 ^ 63
    rw [h2]
    have := Nat.mul_le_mul_right 1152921504606846977 h1
    omega)
  exact ⟨r, hr, trivial⟩

set_option maxHeartbeats 2000000 in
theorem ParseTolerant.correct : ParseTolerant.spec := by
  intro s
  vcgen [ParseTolerant, trimSpace_le, trimPrefix_le, trimLeft_le, containsAny_any, splitN_parts,
    join_small, slice_size, -Std.stringsTrimSpace_spec, -Std.stringsTrimPrefix_spec,
    -Std.stringsTrimLeft_spec, -Std.stringsContainsAny_spec, -Std.stringsSplitN_spec,
    -Std.stringsJoin_spec, -GoString.slice_spec]
  all_goals go_zeta
  all_goals try (go_norm <;> omega)
  all_goals try (go_auto; done)
  -- The parts that `strings.Join` gets, after the second loop, or without it.
  case vc17 =>
    rename_i parts inv k hk _
    have := inv.2.1 k ⟨by omega, by simp only [Go2Lean.natCast_eq_cast]; omega⟩
    simp only [Go2Lean.natCast_eq_cast, Int.toNat_natCast] at this ⊢
    omega
  case vc29 =>
    rename_i parts _ k hk inv
    have := inv.2.2.2.1 k ⟨by omega, by simp only [Go2Lean.natCast_eq_cast]; omega⟩
    simp only [Go2Lean.natCast_eq_cast, Int.toNat_natCast] at this ⊢
    omega
  -- The second loop adds a part "0".
  case vc22 =>
    rename_i parts _ inv _ parts' h k hk _
    simp only [Lean.Order.meet_prop_eq_and] at inv
    rw [h.2]
    split
    · decide
    · exact inv.2.2.1 k ⟨hk.1, by simp only [Go2Lean.natCast_eq_cast] at *; omega⟩

/-! ## The other functions -/

theorem PRVersion.String.correct : PRVersion.String.spec := by
  intro v
  have h := Std.formatUint_size v.VersionNum 10 (by decide)
  simp only [GoString.size] at h
  go_verify [PRVersion.String]
go_spec PRVersion.String.correct

theorem wildcardTypefromInt.correct : wildcardTypefromInt.spec := by
  intro i
  go_verify [wildcardTypefromInt]
go_spec wildcardTypefromInt.correct

theorem versionRange.rangeFunc.correct : versionRange.rangeFunc.spec := by
  intro vr
  go_verify [versionRange.rangeFunc]
go_spec versionRange.rangeFunc.correct

theorem Range.OR.correct : Range.OR.spec := by
  intro rf f
  have h_rf := fun a0 => GoM.triple_returns (GoFunc.call1 rf a0)
  have h_f := fun a0 => GoM.triple_returns (GoFunc.call1 f a0)
  go_verify [Range.OR]
go_spec Range.OR.correct

theorem Range.AND.correct : Range.AND.spec := by
  intro rf f
  have h_rf := fun a0 => GoM.triple_returns (GoFunc.call1 rf a0)
  have h_f := fun a0 => GoM.triple_returns (GoFunc.call1 f a0)
  go_verify [Range.AND]
go_spec Range.AND.correct

theorem inArray.correct : inArray.spec := by
  intro s list
  go_verify [inArray]
go_spec inArray.correct

theorem getWildcardType.correct : getWildcardType.spec := by
  intro vStr
  go_verify [getWildcardType]
go_spec getWildcardType.correct

theorem createVersionFromWildcard.correct : createVersionFromWildcard.spec := by
  intro vStr
  go_verify [createVersionFromWildcard]
go_spec createVersionFromWildcard.correct

theorem incrementMinorVersion.correct : incrementMinorVersion.spec := by
  intro vStr
  exact GoM.triple_true _
go_spec incrementMinorVersion.correct

theorem incrementMajorVersion.correct : incrementMajorVersion.spec := by
  intro vStr
  exact GoM.triple_true _
go_spec incrementMajorVersion.correct

theorem Version.FinalizeVersion.correct : Version.FinalizeVersion.spec := by
  intro v
  go_verify [Version.FinalizeVersion]
go_spec Version.FinalizeVersion.correct

theorem Version.Equals.correct : Version.Equals.spec := by
  intro v o
  go_verify [Version.Equals]
go_spec Version.Equals.correct

theorem Version.EQ.correct : Version.EQ.spec := by
  intro v o
  go_verify [Version.EQ]
go_spec Version.EQ.correct

theorem Version.NE.correct : Version.NE.spec := by
  intro v o
  go_verify [Version.NE]
go_spec Version.NE.correct

theorem Version.GT.correct : Version.GT.spec := by
  intro v o
  go_verify [Version.GT]
go_spec Version.GT.correct

theorem Version.GTE.correct : Version.GTE.spec := by
  intro v o
  go_verify [Version.GTE]
go_spec Version.GTE.correct

theorem Version.GE.correct : Version.GE.spec := by
  intro v o
  go_verify [Version.GE]
go_spec Version.GE.correct

theorem Version.LT.correct : Version.LT.spec := by
  intro v o
  go_verify [Version.LT]
go_spec Version.LT.correct

theorem Version.LTE.correct : Version.LTE.spec := by
  intro v o
  go_verify [Version.LTE]
go_spec Version.LTE.correct

theorem Version.LE.correct : Version.LE.spec := by
  intro v o
  go_verify [Version.LE]
go_spec Version.LE.correct

theorem Version.IncrementPatch.correct : Version.IncrementPatch.spec := by
  intro v
  go_verify [Version.IncrementPatch]
go_spec Version.IncrementPatch.correct

theorem Version.IncrementMinor.correct : Version.IncrementMinor.spec := by
  intro v
  go_verify [Version.IncrementMinor]
go_spec Version.IncrementMinor.correct

theorem Version.IncrementMajor.correct : Version.IncrementMajor.spec := by
  intro v
  go_verify [Version.IncrementMajor]
go_spec Version.IncrementMajor.correct

theorem Version.Validate.correct : Version.Validate.spec := by
  intro v
  go_verify [Version.Validate]
go_spec Version.Validate.correct

theorem Make.correct : Make.spec := by
  intro s
  go_verify [Make]
go_spec Make.correct

theorem MustParse.correct : MustParse.spec := by
  intro s
  go_verify [MustParse]
go_spec MustParse.correct

theorem PRVersion.IsNumeric.correct : PRVersion.IsNumeric.spec := by
  intro v
  go_verify [PRVersion.IsNumeric]
go_spec PRVersion.IsNumeric.correct

theorem NewBuildVersion.correct : NewBuildVersion.spec := by
  intro s
  go_verify [NewBuildVersion]
go_spec NewBuildVersion.correct

theorem Versions.Len.correct : Versions.Len.spec := by
  intro s
  go_verify [Versions.Len]
go_spec Versions.Len.correct

theorem Versions.Swap.correct : Versions.Swap.spec := by
  intro s i j
  go_verify [Versions.Swap]
go_spec Versions.Swap.correct

theorem Versions.Less.correct : Versions.Less.spec := by
  intro s i j
  go_verify [Versions.Less]
go_spec Versions.Less.correct

theorem isDigit_returns (r : Int32) : (Go2Lean.Unicode.IsDigit r).Returns := by
  obtain ⟨v, hv, _⟩ := GoM.ok_of_triple (Go2Lean.Unicode.IsDigit.correct r) trivial
  exact ⟨v, hv⟩

theorem indexDigit (s : GoString) :
    ⦃ True ⦄ Std.stringsIndexFunc s Go2Lean.Unicode.IsDigit
    ⦃ fun r => -1 ≤ r.toInt ∧ r.toInt < (s.size : Int) ⦄ := by
  apply Std.triple_of; intro _
  obtain ⟨r, hr, h, _⟩ := GoM.ok_of_triple (Std.stringsIndexFunc_spec s _) isDigit_returns
  exact ⟨r, hr, h⟩

theorem splitComparatorVersion.correct : splitComparatorVersion.spec := by
  intro s
  unfold splitComparatorVersion
  vcgen [indexDigit, -Std.stringsIndexFunc_spec]
  all_goals go_norm
  all_goals (try simp only [← Int64.toInt_inj] at *)
  all_goals (try go_norm)
  all_goals omega
go_spec splitComparatorVersion.correct

theorem expandWildcardVersion.correct : expandWildcardVersion.spec := by
  intro parts
  exact GoM.triple_true _
go_spec expandWildcardVersion.correct

theorem New.correct : New.spec := by
  intro s
  go_verify [New]
go_spec New.correct

/-! ## `Version.String`

It does not panic if the lists have at most 2^20 parts of at most 2^37 bytes each: the text is
then at most 2^58 + 2^23 bytes. The specs here say only the size of each append. -/

theorem pushAll_size {α : Type} [Inhabited α] (a b : Slice α) :
    ⦃ a.size + b.size < 2 ^ 63 ⦄ a.pushAll b ⦃ fun r => r.size = a.size + b.size ⦄ := by
  apply Std.triple_of; intro h
  obtain ⟨r, hr, h2, -⟩ := GoM.ok_of_triple (Slice.pushAll_spec a b) h
  exact ⟨r, hr, h2⟩

theorem appendUint_size (dst : Slice UInt8) (u : UInt64) :
    ⦃ dst.size + 66 < 2 ^ 63 ⦄ Std.strconvAppendUint dst u 10 ⦃ fun r => r.size ≤ dst.size + 66 ⦄ := by
  apply Std.triple_of; intro h
  obtain ⟨r, hr, -, -, h2⟩ := GoM.ok_of_triple (Std.strconvAppendUint_spec dst u 10) ⟨by decide, h⟩
  exact ⟨r, hr, h2⟩

theorem toSlice_size (s : GoString) : (GoString.toSlice s).data.size = s.data.size := rfl

/-- The precondition as a hypothesis. -/
theorem triple_of_pre {α : Type} {P : Prop} {x : GoM α} {Q : α → Prop}
    (h : P → ⦃ True ⦄ x ⦃ Q ⦄) : ⦃ P ⦄ x ⦃ Q ⦄ :=
  Std.triple_of fun hp => GoM.ok_of_triple (h hp) trivial

/-- The step of an index that is less than a length does not wrap. -/
theorem index_step {i : Int64} {n : Nat} (h0 : 0 ≤ i.toInt) (h : i.toInt < n) (hn : n < 2 ^ 63) :
    (i + 1).toInt = i.toInt + 1 := by
  rw [Int64.toInt_add, show (1 : Int64).toInt = 1 from rfl]
  apply Int.bmod_eq_of_le <;> omega

theorem Version.String.correct : Version.String.spec := by
  intro v
  apply triple_of_pre
  intro ⟨⟨hp, hb⟩, hP, hB⟩
  have hP' : ∀ k : Nat, (v.Pre.at! k).VersionStr.data.size ≤ 137438953472 := by
    intro k
    by_cases h : k < v.Pre.size
    · have := hP k ⟨by omega, by omega⟩
      simp only [Int.toNat_natCast, GoString.size] at this
      omega
    · simp only [Slice.size_eq] at h
      rw [show v.Pre.at! k = default from getElem!_neg _ _ h]
      decide
  have hB' : ∀ k : Nat, (v.Build.at! k).data.size ≤ 137438953472 := by
    intro k
    by_cases h : k < v.Build.size
    · have := hB k ⟨by omega, by omega⟩
      simp only [Int.toNat_natCast, GoString.size] at this
      omega
    · simp only [Slice.size_eq] at h
      rw [show v.Build.at! k = default from getElem!_neg _ _ h]
      decide
  clear hP hB
  simp only [Slice.at!] at hP' hB'
  have hP0 := hP' 0
  have hB0 := hB' 0
  have hlp : v.Pre.len.toInt = v.Pre.data.size := Slice.toInt_len _
  have hlb : v.Build.len.toInt = v.Build.data.size := Slice.toInt_len _
  vcgen [Version.String, pushAll_size, appendUint_size, -Slice.pushAll_spec, -Std.strconvAppendUint_spec]
  all_goals try (go_norm; omega)
  all_goals go_zeta
  all_goals simp only [toSlice_size, show Int64.toInt 0 = 0 from rfl, show Int64.toInt 1 = 1 from rfl, Int.toNat_zero, Int.toNat_one, Slice.toInt_len, Slice.size_eq, Go2Lean.natCast_eq_cast] at *
  all_goals try omega
  -- The bodies of the two loops: the element of this pass, and the next index.
  all_goals first
    | (have hlt := ‹i_1 < Slice.len (_ : Slice GoString)›
       have hs := ‹(_ : Int) = _ - 1 ∧ ∀ k : Nat, k < (_ : Slice GoString).data.size → _›
       simp only [Lean.Order.meet_prop_eq_and, Int64.lt_iff_toInt_lt, Slice.toInt_len,
         Slice.size_eq] at *
       have he := hs.2 i_1.toInt.toNat (by omega)
       have hm := hB' (1 + i_1.toInt.toNat)
       rw [← he] at hm
       first
         | omega
         | (rw [index_step (by omega) hlt (by omega)]; omega))
    | (have hlt := ‹i < Slice.len (_ : Slice PRVersion)›
       have hs := ‹(_ : Int) = _ - 1 ∧ ∀ k : Nat, k < (_ : Slice PRVersion).data.size → _›
       simp only [Lean.Order.meet_prop_eq_and, Int64.lt_iff_toInt_lt, Slice.toInt_len,
         Slice.size_eq] at *
       have he := hs.2 i.toInt.toNat (by omega)
       have hm := hP' (1 + i.toInt.toNat)
       rw [← he] at hm
       first
         | omega
         | (rw [index_step (by omega) hlt (by omega)]; omega))
go_spec Version.String.correct

theorem FinalizeVersion.correct : FinalizeVersion.spec := by
  intro s
  go_verify [FinalizeVersion]
go_spec FinalizeVersion.correct

theorem Version.Value.correct : Version.Value.spec := by
  intro v
  go_verify [Version.Value]
go_spec Version.Value.correct

theorem Version.MarshalJSON.correct : Version.MarshalJSON.spec := by
  intro v
  go_verify [Version.MarshalJSON]
go_spec Version.MarshalJSON.correct

end semver
