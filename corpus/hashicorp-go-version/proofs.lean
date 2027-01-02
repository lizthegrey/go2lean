/-
Proofs of the contracts of package version, and the headline theorems of the
corpus entry (corpus/hashicorp-go-version/README.md): `Compare_returns` and
`Compare_order`. The class of versions of the second is `Ordered`.
-/
import version_gen

open Go2Lean Std.WP
set_option linter.unusedVariables false

namespace version

theorem i0 : Int64.toInt 0 = 0 := rfl

theorem lt_len {α : Type} {i : Int64} {s : Slice α} : i < s.len ↔ i.toInt < s.data.size := by
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size]

theorem succ {i : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt < 2 ^ 63 - 1) : (i + 1).toInt = i.toInt + 1 := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by have : Int64.toInt 1 = 1 := rfl; omega) (by have : Int64.toInt 1 = 1 := rfl; omega)

/-! ## The text of a version -/

/-- The segments, with a dot before each but the first. -/
def segText : List Int64 → List UInt8
  | [] => []
  | s :: t => (Strconv.itoa s).data.toList ++ t.flatMap fun x => 46 :: (Strconv.itoa x).data.toList

theorem segText_snoc (l : List Int64) (x : Int64) :
    segText (l ++ [x]) = segText l ++ (if l = [] then [] else [46]) ++ (Strconv.itoa x).data.toList := by
  cases l with
  | nil => simp [segText]
  | cons a l => simp [segText]

def text (v : Version) : List UInt8 :=
  segText v.segments.data.toList ++ (if v.pre = default then [] else 45 :: v.pre.data.toList) ++
    (if v.metadata = default then [] else 43 :: v.metadata.data.toList)

/-- The sizes for which `Compare` is proved. -/
def Small (v : Version) : Prop :=
  v.segments.data.size ≤ 2 ^ 56 ∧ v.pre.data.size ≤ 2 ^ 60 ∧ v.metadata.data.size ≤ 2 ^ 60

theorem get_some {α : Type} (a : α) : Ptr.get (some a) = (pure a : GoM α) := rfl

theorem push_list (s : Slice UInt8) (x : UInt8) :
    ⦃ s.data.size + 1 < 2 ^ 63 ⦄ s.push x ⦃ fun r => r.data.toList = s.data.toList ++ [x] ∧ r.data.size = s.data.size + 1 ⦄ := by
  apply Std.triple_of
  intro h
  have h' : s.data.size + 1 < 2 ^ 63 := h
  exact ⟨_, dite_eq_left h', by simp, by simp⟩

theorem pushAll_list (s t : Slice UInt8) :
    ⦃ s.data.size + t.data.size < 2 ^ 63 ⦄ s.pushAll t
    ⦃ fun r => r.data.toList = s.data.toList ++ t.data.toList ∧ r.data.size = s.data.size + t.data.size ⦄ := by
  apply Std.triple_of
  intro h
  exact ⟨_, Slice.pushAll_eq _ _ h, by simp, by simp⟩

theorem append_list (dst : Slice UInt8) (i : Int64) :
    ⦃ dst.data.size + 66 < 2 ^ 63 ⦄ Std.strconvAppendInt dst i 10
    ⦃ fun r => r.data.toList = dst.data.toList ++ (Strconv.itoa i).data.toList ∧ r.data.size ≤ dst.data.size + 66 ⦄ := by
  apply Std.triple_of
  intro h
  obtain ⟨r, hr, h1, _, h3⟩ := GoM.ok_of_triple (Std.strconvAppendInt_spec dst i 10) ⟨by decide, h⟩
  exact ⟨r, hr, by rw [h1, Strconv.formatInt_ten], h3⟩

theorem swapBuf (s : Slice Int64) (l : Lean.Loop) (init : Slice UInt8 × Int64)
    (f : Unit → _ → GoM (ForInStep _)) (I J : Bool → _ → Prop) (m : _ → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk J) m := rfl

def BufInv (s : Slice Int64) (d : Bool) (x : Slice UInt8 × Int64) : Prop :=
  0 ≤ x.2.toInt ∧ x.2.toInt ≤ s.data.size ∧ x.1.data.size ≤ 67 * x.2.toInt.toNat ∧
    x.1.data.toList = segText (s.data.toList.take x.2.toInt.toNat) ∧ (d = true → x.2.toInt = s.data.size)

section buf
variable {s : Slice Int64} {b c : Slice UInt8} {i : Int64} {m : Nat}

theorem BufInv.init : BufInv s false (default, 0) :=
  ⟨Int.le_refl _, Int.natCast_nonneg _, Nat.zero_le _, by simp [segText, i0]; rfl, by simp⟩

theorem BufInv.stop (h : BufInv s false (b, i)) (hi : ¬ i < s.len) : BufInv s true (b, i) := by
  have hi := mt lt_len.mpr hi
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  exact ⟨h1, h2, h3, h4, fun _ => by dsimp only at *; omega⟩

theorem BufInv.done (h : BufInv s true (b, i)) (hs : s.data.size ≤ 2 ^ 56) :
    b.data.toList = segText s.data.toList ∧ b.data.size ≤ 67 * 2 ^ 56 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h5 := h5 rfl
  dsimp only at *
  refine ⟨?_, by omega⟩
  rw [h4, h5, List.take_of_length_le (by rw [Array.length_toList]; omega)]

theorem BufInv.lo (h : BufInv s false (b, i)) (hi : i < s.len) (hs : s.data.size ≤ 2 ^ 56) :
    0 ≤ i.toInt ∧ i.toInt < s.data.size ∧ b.data.size ≤ 67 * 2 ^ 56 ∧ (i + 1).toInt = i.toInt + 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hi := lt_len.mp hi
  dsimp only at *
  exact ⟨h1, hi, by omega, succ h1 (by omega)⟩

theorem BufInv.step (h : BufInv s false (b, i)) (hi : i < s.len) (hs : s.data.size ≤ 2 ^ 56)
    (hc : c.data.toList = b.data.toList ++ (if i.toInt = 0 then [] else [46]) ++ (Strconv.itoa s.data[i.toInt.toNat]!).data.toList)
    (hz : c.data.size ≤ b.data.size + 67) : BufInv s false (c, i + 1) := by
  obtain ⟨l1, l2, l3, l4⟩ := h.lo hi hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at *
  refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, by simp⟩
  dsimp only
  have hn : i.toInt.toNat < s.data.toList.length := by rw [Array.length_toList]; omega
  rw [l4, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega, List.take_succ_eq_append_getElem hn, segText_snoc, hc, h4,
    Array.getElem_toList, ← getElem!_pos s.data _ (by omega)]
  congr 2
  by_cases h0 : i.toInt = 0
  · simp [h0]
  · have : s.data.toList.take i.toInt.toNat ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega
    rw [ite_eq_right h0, ite_eq_right this]

theorem BufInv.less (h : ((s.data.size : Int) - i.toInt).toNat = m ∧ BufInv s false (b, i)) (hi : i < s.len) (hs : s.data.size ≤ 2 ^ 56) :
    ((s.data.size : Int) - (i + 1).toInt).toNat < m := by
  have := h.2.lo hi hs; omega

theorem pos_iff {i : Int64} : 0 < i ↔ 0 < i.toInt := Int64.lt_iff_toInt_lt
end buf

attribute [local irreducible] BufInv in
theorem bytes_spec (v : Version) (h : Small v) :
    ⦃ True ⦄ Version.bytes (some v) ⦃ fun r => r.data.toList = text v ⦄ := by
  unfold Version.bytes
  simp only [get_some, pure_bind]
  simp only [swapBuf v.segments (J := BufInv v.segments)]
  vcgen [push_list, pushAll_list, append_list, -Slice.push_spec, -Slice.pushAll_spec, -Std.strconvAppendInt_spec]
  all_goals try simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat, Slice.toInt_len,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure, Lean.Order.CompleteLattice.ofProp_prop_eq,
    Slice.size, Go2Lean.natCast_eq_cast, Decidable.not_not] at *
  case vc1 => exact BufInv.init
  case vc21 => rename_i hi hI; exact BufInv.stop hI.2 hi
  case vc12 | vc13 => rename_i hi hI; have hl := hI.2.lo hi h.1; omega
  case vc14 | vc18 => rename_i hi _ hz hI; have hl := hI.2.lo hi h.1; omega
  case vc15 => rename_i hi _ hz _ hp hI; have hl := hI.2.lo hi h.1; omega
  case vc16 => rename_i hi _ hz _ hp _ hq hI; have hl := hI.2.lo hi h.1; exact BufInv.less hI hi h.1
  case vc19 => rename_i hi _ hz _ hq hI; have hl := hI.2.lo hi h.1; exact BufInv.less hI hi h.1
  case vc17 =>
    rename_i hi _ hz _ hp _ hq hI
    have hl := hI.2.lo hi h.1
    have hz := pos_iff.mp hz
    exact BufInv.step hI.2 hi h.1 (by rw [ite_eq_right (by omega), hq.1, hp.1]) (by omega)
  case vc20 =>
    rename_i hi _ hz _ hq hI
    have hl := hI.2.lo hi h.1
    have hz := mt pos_iff.mpr hz
    exact BufInv.step hI.2 hi h.1 (by rw [ite_eq_left (by omega), hq.1, List.append_nil]) (by omega)
  all_goals
    have hd := BufInv.done ‹BufInv _ true _› h.1
    obtain ⟨z1, z2, z3⟩ := h
    have p1 : v.pre.toSlice.data = v.pre.data := rfl
    have p2 : v.metadata.toSlice.data = v.metadata.data := rfl
    simp only [p1, p2] at *
    first
    | omega
    | (simp_all only [text, ite_true, ite_false, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]; done)
    | trace_state

theorem String_spec (v : Version) (h : Small v) :
    ⦃ True ⦄ Version.String (some v) ⦃ fun r => r.data.toList = text v ⦄ := by
  unfold Version.String
  vcgen [bytes_spec]
  all_goals first | exact h | assumption

theorem Segments64_spec (v : Version) : ⦃ True ⦄ Version.Segments64 (some v) ⦃ fun r => r = v.segments ⦄ := by
  apply Std.triple_of
  intro _
  have hn : 0 ≤ (v.segments.len).toInt := by rw [Slice.toInt_len]; exact Int.natCast_nonneg _
  obtain ⟨a, ha, ha1, _⟩ := GoM.ok_of_triple (Slice.make_spec (α := Int64) v.segments.len) hn
  obtain ⟨r, hr, h1, _, h3⟩ := GoM.ok_of_triple (Slice.copyInto_spec a v.segments) trivial
  have hs : a.data.size = v.segments.data.size := by
    rw [Slice.toInt_len] at ha1; exact Int.ofNat_inj.mp ha1
  have he : r.2 = v.segments := by
    obtain ⟨n, x⟩ := r
    have hd : x.data = v.segments.data := by
      apply Array.ext
      · exact h1.trans hs
      · intro k hk hk'
        have := h3 k (show k < a.data.size by rw [hs]; exact hk')
        rw [ite_eq_left hk'] at this
        simpa [Slice.at!, getElem!_pos, hk, hk'] using this
    cases x; cases hv : v.segments; simp_all
  refine ⟨r.2, ?_, he⟩
  unfold Version.Segments64
  simp only [get_some, pure_bind]
  rw [ha]
  show (do let r ← Slice.copyInto a v.segments; pure r.2) = _
  rw [hr]; rfl

theorem Prerelease_eq (v : Version) : Version.Prerelease (some v) = pure v.pre := rfl

theorem swapG {β : Type} (l : Lean.Loop) (init : Option β × Int64)
    (f : Unit → _ → GoM (ForInStep _)) (I J : Bool → _ → Prop) (m : _ → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk J) m := rfl

macro "norm" : tactic => `(tactic| (
  all_goals try simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat, Slice.toInt_len,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure, Lean.Order.CompleteLattice.ofProp_prop_eq,
    Slice.size, Go2Lean.natCast_eq_cast, Decidable.not_not] at *))

theorem allZero_spec (s : Slice Int64) : ⦃ True ⦄ allZero s ⦃ fun _ => True ⦄ := by
  unfold allZero
  go_verify []

theorem ok_bind {α β : Type} (x : α) (f : α → GoM β) : (Except.ok x >>= f) = f x := rfl

/-- The loop of `equalSegments`. -/
def EqInv (a b : Slice Int64) (d : Bool) (ret : Option Bool) (i : Int64) : Prop :=
  match ret with
  | some r => r = false ∧ a.data ≠ b.data
  | none => 0 ≤ i.toInt ∧ i.toInt ≤ a.data.size ∧ (∀ k : Nat, k < i.toInt.toNat → a.data[k]! = b.data[k]!) ∧
      (d = true → i.toInt = a.data.size)

section eq
variable {a b : Slice Int64} {ret : Option Bool} {i i' : Int64}

theorem EqInv.none {d : Bool} (h : EqInv a b false ret i) (hr : ret = Option.none) : 0 ≤ i.toInt ∧ i.toInt ≤ a.data.size ∧
    (∀ k : Nat, k < i.toInt.toNat → a.data[k]! = b.data[k]!) := by subst hr; exact ⟨h.1, h.2.1, h.2.2.1⟩
end eq

theorem len_eq {a b : Slice Int64} : a.len = b.len ↔ a.data.size = b.data.size := by
  rw [← Int64.toInt_inj, Slice.toInt_len, Slice.toInt_len, Slice.size, Slice.size]; omega

/-- The loop with the condition that it goes on only without a result. -/
def EqLoop (a b : Slice Int64) (d : Bool) (x : Option Bool × Int64) : Prop :=
  EqInv a b d x.1 x.2 ∧ (d = false → x.1 = none)

theorem EqLoop.at {a b : Slice Int64} {ret : Option Bool} {i : Int64} (h : EqLoop a b false (ret, i)) (hi : i < a.len) :
    ret = none ∧ 0 ≤ i.toInt ∧ i.toInt < a.data.size ∧ (∀ k : Nat, k < i.toInt.toNat → a.data[k]! = b.data[k]!) ∧
      (i + 1).toInt = i.toInt + 1 := by
  obtain ⟨h, hr⟩ := h
  have hr := hr rfl
  dsimp only at hr h
  subst hr
  have hz := a.size_lt
  have hi := lt_len.mp hi
  exact ⟨rfl, h.1, hi, h.2.2.1, succ h.1 (by have := h.2.1; omega)⟩

theorem equalSegments_spec (v o : Version) :
    ⦃ True ⦄ Version.equalSegments (some v) (some o) ⦃ fun r => r = true ↔ v.segments.data = o.segments.data ⦄ := by
  unfold Version.equalSegments
  apply Std.triple_of
  intro _
  obtain ⟨a, ha, rfl⟩ := GoM.ok_of_triple (Segments64_spec v) trivial
  obtain ⟨b, hb, rfl⟩ := GoM.ok_of_triple (Segments64_spec o) trivial
  rw [ha, hb]
  refine GoM.ok_of_triple (P := True) ?_ trivial
  simp only [ok_bind]
  rw [swapG (J := EqLoop v.segments o.segments)]
  vcgen
  norm
  case vc1 => rename_i h1; exact ⟨fun h => h.elim, fun h => h1 (len_eq.mpr (by rw [h]))⟩
  case vc2 => exact ⟨⟨Int.le_refl _, Int.natCast_nonneg _, fun k hk => absurd hk (Nat.not_lt_zero _), by simp⟩, fun _ => rfl⟩
  case vc3 =>
    rename_i hL _ hr h1
    subst hr
    obtain ⟨⟨h1, h2⟩, _⟩ := hL
    exact ⟨fun h => (by rw [h1] at h; cases h), fun h => absurd h h2⟩
  case vc4 =>
    rename_i hL hr h1
    subst hr
    have hs := len_eq.mp h1
    obtain ⟨⟨h1, h2, h3, h4⟩, _⟩ := hL
    have h4 := h4 rfl
    dsimp only at h3 h4
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    apply Array.ext hs
    intro k hk hk'
    have := h3 k (by omega)
    rwa [getElem!_pos v.segments.data k hk, getElem!_pos o.segments.data k hk'] at this
  case vc12 =>
    rename_i hi _ hL
    obtain ⟨hL, hr⟩ := hL.2
    have hr := hr rfl
    dsimp only at hr hL
    subst hr
    have hi := mt lt_len.mpr hi
    have := hL.2.1
    exact ⟨⟨hL.1, hL.2.1, hL.2.2.1, fun _ => by dsimp only; omega⟩, by simp⟩
  case vc5 | vc6 => rename_i hi h1 hL; have := EqLoop.at hL.2 hi; omega
  case vc7 | vc8 => rename_i hi _ h1 hL; have := EqLoop.at hL.2 hi; have := len_eq.mp h1; omega
  case vc9 =>
    rename_i hi _ _ hne h1 hL
    exact ⟨⟨rfl, fun h => hne (by rw [h])⟩, by simp⟩
  case vc10 => rename_i hi _ _ h1 hL he; have := EqLoop.at hL.2 hi; omega
  case vc11 =>
    rename_i i _ hi _ _ h1 hL he
    obtain ⟨rfl, h2, h3, h4, h5⟩ := EqLoop.at hL.2 hi
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, fun k hk => ?_, by simp⟩, fun _ => rfl⟩
    dsimp only at hk
    by_cases hq : k = i.toInt.toNat
    · rw [hq]; exact he
    · exact h4 k (by omega)

/-! ## The parts of a prerelease -/

/-- `comparePart`, as a function. -/
def partCmp (a b : GoString) : Int64 :=
  if a = b then 0
  else if a = default then (if (Strconv.parseInt b 10 64).2.isSome then 1 else -1)
  else if b = default then (if (Strconv.parseInt a 10 64).2.isSome then -1 else 1)
  else if (Strconv.parseInt a 10 64).2.isSome then
    if (Strconv.parseInt b 10 64).2.isSome then
      (if a > b then 1 else if (Strconv.parseInt a 10 64).1 > (Strconv.parseInt b 10 64).1 then 1 else -1)
    else 1
  else if (Strconv.parseInt b 10 64).2.isSome then -1
  else if (Strconv.parseInt a 10 64).1 > (Strconv.parseInt b 10 64).1 then 1 else -1

theorem comparePart_eq (a b : GoString) : comparePart a b = pure (partCmp a b) := by
  unfold comparePart partCmp Std.strconvParseInt
  simp only [pure_bind]
  by_cases h : a = b
  · simp [h]
  · cases h1 : (Strconv.parseInt a 10 64).2 <;> cases h2 : (Strconv.parseInt b 10 64).2 <;>
      by_cases h3 : a = default <;> by_cases h4 : b = default <;> (try simp_all) <;> (try split) <;> (try simp_all) <;> (try split) <;> (try simp_all)

theorem partCmp_range (a b : GoString) : partCmp a b = -1 ∨ partCmp a b = 0 ∨ partCmp a b = 1 := by
  unfold partCmp
  repeat' split
  all_goals simp

/-- The first of `n` results, from `i` on, that is not 0. -/
def firstNZ (f : Nat → Int64) (i : Nat) : Nat → Int64
  | 0 => 0
  | n + 1 => if f i ≠ 0 then f i else firstNZ f (i + 1) n

def parts (v : GoString) : List GoString := Strings.split v (GoString.ofList [46])
def partAt (l : List GoString) (i : Nat) : GoString := l.getD i default

/-- `comparePrereleases`, as a function. -/
def preCmp (v o : GoString) : Int64 :=
  if v = o then 0
  else firstNZ (fun i => partCmp (partAt (parts v) i) (partAt (parts o) i)) 0 (max (parts v).length (parts o).length)

def dot : GoString := GoString.ofList [46]

theorem split_ok (v : GoString) (hv : v.data.size ≤ 2 ^ 60) :
    ∃ r : Slice GoString, Std.stringsSplit v dot = .ok r ∧ r.data.toList = parts v ∧ r.data.size < 2 ^ 62 := by
  have hl := Strings.length_split v dot
  have hs : (Strings.split v dot).length < 2 ^ 63 := by
    have : v.size = v.data.size := rfl
    omega
  refine ⟨_, dite_eq_left hs, by simp [parts, dot], ?_⟩
  have : v.size = v.data.size := rfl
  simp only [List.size_toArray]; omega

/-- The function that the loop of `comparePrereleases` looks through. -/
def at2 (a b : Slice GoString) (i : Nat) : Int64 := partCmp (partAt a.data.toList i) (partAt b.data.toList i)

/-- The loop of `comparePrereleases`. -/
def PreLoop (a b : Slice GoString) (n : Nat) (d : Bool) (x : Option Int64 × Int64) : Prop :=
  match x.1 with
  | some r => d = true ∧ firstNZ (at2 a b) 0 n = r
  | none => 0 ≤ x.2.toInt ∧ x.2.toInt ≤ n ∧ firstNZ (at2 a b) x.2.toInt.toNat (n - x.2.toInt.toNat) = firstNZ (at2 a b) 0 n ∧
      (d = true → x.2.toInt = n)

section pre
variable {a b : Slice GoString} {n : Nat} {ret : Option Int64} {i i' : Int64} {c : Int64}

theorem partAt_eq (a : Slice GoString) (k : Nat) : partAt a.data.toList k = if k < a.data.size then a.data[k]! else default := by
  unfold partAt
  split
  · rename_i h
    rw [getElem!_pos a.data k h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Array.length_toList]; exact h)]
    simp
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [Array.length_toList]; omega)]; rfl

theorem PreLoop.init : PreLoop a b n false (none, 0) :=
  ⟨Int.le_refl _, Int.natCast_nonneg _, rfl, by simp⟩

theorem PreLoop.at (h : PreLoop a b n false (ret, i)) :
    ret = none ∧ 0 ≤ i.toInt ∧ i.toInt ≤ n ∧ firstNZ (at2 a b) i.toInt.toNat (n - i.toInt.toNat) = firstNZ (at2 a b) 0 n := by
  cases ret with
  | some r => exact absurd h.1 (by decide)
  | none => exact ⟨rfl, h.1, h.2.1, h.2.2.1⟩

theorem firstNZ_step {f : Nat → Int64} {k n : Nat} (h : k < n) :
    firstNZ f k (n - k) = if f k ≠ 0 then f k else firstNZ f (k + 1) (n - (k + 1)) := by
  rw [show n - k = (n - (k + 1)) + 1 by omega, firstNZ]

theorem PreLoop.found (h : PreLoop a b n false (ret, i)) (hi : i.toInt < n) (e : at2 a b i.toInt.toNat = c) (hc : ¬ c = 0) :
    PreLoop a b n true (some c, i') := by
  obtain ⟨rfl, h1, h2, h3⟩ := h.at
  refine ⟨rfl, ?_⟩
  rw [← h3, firstNZ_step (by omega), e, ite_eq_left hc]

theorem PreLoop.step (h : PreLoop a b n false (ret, i)) (hi : i.toInt < n) (hn : n < 2 ^ 62) (e : at2 a b i.toInt.toNat = c) (hc : c = 0) :
    PreLoop a b n false (ret, i + 1) := by
  obtain ⟨rfl, h1, h2, h3⟩ := h.at
  have e1 := succ (i := i) h1 (by omega)
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, by simp⟩
  dsimp only
  rw [← h3, e1, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega, firstNZ_step (k := i.toInt.toNat) (by omega), e, ite_eq_right (by simp [hc])]

theorem PreLoop.stop (h : PreLoop a b n false (ret, i)) (hi : ¬ i.toInt < n) : PreLoop a b n true (ret, i) := by
  obtain ⟨rfl, h1, h2, h3⟩ := h.at
  exact ⟨h1, h2, h3, fun _ => by dsimp only; omega⟩

theorem PreLoop.got (h : PreLoop a b n true (some c, i)) : c = firstNZ (at2 a b) 0 n := h.2.symm
theorem PreLoop.zero (h : PreLoop a b n true (none, i)) : 0 = firstNZ (at2 a b) 0 n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := h4 rfl
  dsimp only at *
  rw [← h3, this]; simp [firstNZ]
end pre

theorem comparePrereleases_spec (v o : GoString) (hv : v.data.size ≤ 2 ^ 60) (ho : o.data.size ≤ 2 ^ 60) :
    ⦃ True ⦄ comparePrereleases v o ⦃ fun r => r = preCmp v o ⦄ := by
  by_cases hvo : v = o
  · subst hvo
    exact Std.triple_of fun _ => ⟨0, by simp [comparePrereleases] <;> rfl, by simp [preCmp]⟩
  obtain ⟨a, ha, ha1, ha2⟩ := split_ok v hv
  obtain ⟨b, hb, hb1, hb2⟩ := split_ok o ho
  have key : ∀ n : Int64, n = (if b.len < a.len then a.len else b.len) → n.toInt = (max a.data.size b.data.size : Nat) := by
    intro n hn
    subst hn
    have := Int64.lt_iff_toInt_lt (x := b.len) (y := a.len)
    rw [Slice.toInt_len, Slice.toInt_len, Slice.size, Slice.size] at this
    split
    · rename_i h; have := this.mp h; rw [Slice.toInt_len, Slice.size]; omega
    · rename_i h; have := mt this.mpr h; rw [Slice.toInt_len, Slice.size]; omega
  unfold comparePrereleases
  simp only [ite_eq_right hvo, comparePart_eq, pure_bind, show GoString.ofList [46] _ = dot from rfl]
  rw [ha, hb]
  simp only [ok_bind]
  simp only [swapG (J := PreLoop a b (max a.data.size b.data.size))]
  have hp : preCmp v o = firstNZ (at2 a b) 0 (max a.data.size b.data.size) := by
    rw [preCmp, ite_eq_right hvo, ← ha1, ← hb1, Array.length_toList, Array.length_toList]; rfl
  rw [hp]
  clear hp ha1 hb1 ha hb hv ho hvo key
  have hn : max a.data.size b.data.size < 2 ^ 62 := by omega
  clear ha2 hb2
  revert hn
  generalize hN : max a.data.size b.data.size = N
  intro hn
  vcgen
  norm
  all_goals try simp only [lt_len, Slice.toInt_len, Slice.size] at *
  all_goals first
    | exact PreLoop.init
    | (rename PreLoop _ _ _ true _ => hL
       first
       | (rename _ = some _ => hr; subst hr; exact hL.got)
       | (rename _ = none => hr; subst hr; exact hL.zero))
    | (rename _ ∧ PreLoop _ _ _ false _ => hL
       have hz := hL.2.at
       first
       | omega
       | (rw [succ hz.2.1 (by omega)]; omega)
       | exact hL.2.stop (by omega))
    | (rename _ ∧ PreLoop _ _ _ false _ => hL
       rename partCmp _ _ = 0 => he
       have hz := hL.2.at
       first
       | (rw [succ hz.2.1 (by omega)]; omega)
       | (refine hL.2.step (by omega) hn ?_ he
          rw [at2, partAt_eq, partAt_eq]
          first
          | rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          | rw [ite_eq_left (by omega), ite_eq_right (by omega)]
          | rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          | rw [ite_eq_right (by omega), ite_eq_right (by omega)]))
    | (rename _ ∧ PreLoop _ _ _ false _ => hL
       rename ¬ partCmp _ _ = 0 => he
       have hz := hL.2.at
       refine hL.2.found (by omega) ?_ he
       rw [at2, partAt_eq, partAt_eq]
       first
       | rw [ite_eq_left (by omega), ite_eq_left (by omega)]
       | rw [ite_eq_left (by omega), ite_eq_right (by omega)]
       | rw [ite_eq_right (by omega), ite_eq_left (by omega)]
       | rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    | trace_state

/-- The comparison of two segments. -/
def segCmp (x y : Int64) : Int64 := if x = y then 0 else if x < y then -1 else 1

def Tri (r : Int64) : Prop := r = -1 ∨ r = 0 ∨ r = 1

/-- The first segment that differs. -/
def seg2 (a b : Slice Int64) (i : Nat) : Int64 := segCmp a.data[i]! b.data[i]!

/-- What the loop of `Compare` gives: -1, 0 or 1, and for the same number of
segments the comparison of the first ones that differ. -/
def SegRes (a b : Slice Int64) (r : Int64) : Prop :=
  Tri r ∧ (a.data.size = b.data.size → r = firstNZ (seg2 a b) 0 a.data.size)

def SegLoop (a b : Slice Int64) (d : Bool) (x : Option Int64 × Int64) : Prop :=
  match x.1 with
  | some r => d = true ∧ SegRes a b r
  | none => (d = false → 0 ≤ x.2.toInt ∧ x.2.toInt ≤ a.data.size ∧ x.2.toInt ≤ b.data.size ∧
        firstNZ (seg2 a b) x.2.toInt.toNat (a.data.size - x.2.toInt.toNat) = firstNZ (seg2 a b) 0 a.data.size) ∧
      (d = true → SegRes a b 0)

theorem pred_lt {a : Slice Int64} {i : Int64} : a.len - 1 < i ↔ (a.data.size : Int) - 1 < i.toInt := by
  have hz := a.size_lt
  have e : (a.len - 1).toInt = a.data.size - 1 := by
    rw [Int64.toInt_sub, Slice.toInt_len, Slice.size]
    exact Int.bmod_eq_of_le (by have : Int64.toInt 1 = 1 := rfl; omega) (by have : Int64.toInt 1 = 1 := rfl; omega)
  rw [Int64.lt_iff_toInt_lt, e]

section seg
variable {a b : Slice Int64} {ret : Option Int64} {i i' : Int64} {r : Int64}

theorem SegLoop.init : SegLoop a b false (none, 0) :=
  ⟨fun _ => ⟨Int.le_refl _, Int.natCast_nonneg _, Int.natCast_nonneg _, rfl⟩, by simp⟩

theorem SegLoop.at (h : SegLoop a b false (ret, i)) : ret = none ∧ 0 ≤ i.toInt ∧ i.toInt ≤ a.data.size ∧ i.toInt ≤ b.data.size ∧
    firstNZ (seg2 a b) i.toInt.toNat (a.data.size - i.toInt.toNat) = firstNZ (seg2 a b) 0 a.data.size := by
  cases ret with
  | some r => exact absurd h.1 (by decide)
  | none => exact ⟨rfl, h.1 rfl⟩

theorem SegLoop.got (h : SegLoop a b true (some r, i)) : SegRes a b r := h.2
theorem SegLoop.zero (h : SegLoop a b true (none, i)) : SegRes a b 0 := h.2 rfl

theorem SegLoop.other (hs : a.data.size ≠ b.data.size) (hr : Tri r) : SegLoop a b true (some r, i) :=
  ⟨rfl, hr, fun h => absurd h hs⟩

theorem SegLoop.break (h : SegLoop a b false (ret, i)) (hs : a.data.size ≠ b.data.size) : SegLoop a b true (ret, i) := by
  obtain ⟨rfl, _⟩ := h.at
  exact ⟨by simp, fun _ => ⟨.inr (.inl rfl), fun h => absurd h hs⟩⟩

theorem SegLoop.stop (h : SegLoop a b false (ret, i)) (hi : a.data.size = b.data.size → ¬ i.toInt < a.data.size) :
    SegLoop a b true (ret, i) := by
  obtain ⟨rfl, h1, h2, h3, h4⟩ := h.at
  refine ⟨by simp, fun _ => ⟨.inr (.inl rfl), fun h => ?_⟩⟩
  have := hi h
  rw [← h4, show a.data.size - i.toInt.toNat = 0 by omega]; rfl

theorem SegLoop.step (h : SegLoop a b false (ret, i)) (ha : i.toInt < a.data.size) (hb : i.toInt < b.data.size)
    (hz : a.data.size < 2 ^ 57) (he : a.data[i.toInt.toNat]! = b.data[i.toInt.toNat]!) : SegLoop a b false (ret, i + 1) := by
  obtain ⟨rfl, h1, h2, h3, h4⟩ := h.at
  have e := succ (i := i) h1 (by omega)
  refine ⟨fun _ => ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩, by simp⟩
  dsimp only
  rw [← h4, e, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega, firstNZ_step (k := i.toInt.toNat) (by omega),
    ite_eq_right (fun h => h (by rw [seg2, segCmp, ite_eq_left he]))]

theorem SegLoop.found (h : SegLoop a b false (ret, i)) (ha : i.toInt < a.data.size)
    (he : ¬ a.data[i.toInt.toNat]! = b.data[i.toInt.toNat]!) (hr : r = if a.data[i.toInt.toNat]! < b.data[i.toInt.toNat]! then -1 else 1) :
    SegLoop a b true (some r, i') := by
  obtain ⟨rfl, h1, h2, h3, h4⟩ := h.at
  have hc : seg2 a b i.toInt.toNat = r := by rw [seg2, segCmp, ite_eq_right he, hr]
  have ht : Tri r ∧ r ≠ 0 := by rw [hr]; split <;> simp [Tri]
  refine ⟨rfl, ht.1, fun _ => ?_⟩
  rw [← h4, firstNZ_step (by omega), hc, ite_eq_left ht.2]
end seg

/-- What `Compare` gives. -/
def Res (v o : Version) (r : Int64) : Prop :=
  if text v = text o then r = 0
  else if v.segments.data = o.segments.data then
    r = if v.pre = default ∧ o.pre = default then 0 else if v.pre = default then 1 else if o.pre = default then -1
      else preCmp v.pre o.pre
  else SegRes v.segments o.segments r

theorem str_eq {a b : GoString} : a = b ↔ a.data.toList = b.data.toList :=
  ⟨fun h => by rw [h], fun h => GoString.ext' h⟩

theorem Res_text {v o : Version} (h : text v = text o) : Res v o = fun r => r = 0 := by
  funext r; rw [Res, ite_eq_left h]
theorem Res_pre {v o : Version} (h : ¬ text v = text o) (h2 : v.segments.data = o.segments.data) : Res v o = fun r =>
    r = if v.pre = default ∧ o.pre = default then 0 else if v.pre = default then 1 else if o.pre = default then -1
      else preCmp v.pre o.pre := by
  funext r; rw [Res, ite_eq_right h, ite_eq_left h2]
theorem Res_seg {v o : Version} (h : ¬ text v = text o) (h2 : ¬ v.segments.data = o.segments.data) :
    Res v o = SegRes v.segments o.segments := by
  funext r; rw [Res, ite_eq_right h, ite_eq_right h2]

theorem Compare_spec (v o : Version) (hv : Small v) (ho : Small o) :
    ⦃ True ⦄ Version.Compare (some v) (some o) ⦃ Res v o ⦄ := by
  apply Std.triple_of
  intro _
  obtain ⟨t, ht, ht'⟩ := GoM.ok_of_triple (String_spec v hv) trivial
  obtain ⟨u, hu, hu'⟩ := GoM.ok_of_triple (String_spec o ho) trivial
  obtain ⟨e, he, he'⟩ := GoM.ok_of_triple (equalSegments_spec v o) trivial
  obtain ⟨a, ha, ha'⟩ := GoM.ok_of_triple (Segments64_spec v) trivial
  obtain ⟨b, hb, hb'⟩ := GoM.ok_of_triple (Segments64_spec o) trivial
  obtain ⟨p, hp, hp'⟩ := GoM.ok_of_triple (comparePrereleases_spec v.pre o.pre hv.2.1 ho.2.1) trivial
  subst ha'; subst hb'; subst hp'
  refine GoM.ok_of_triple (P := True) ?_ trivial
  unfold Version.Compare
  simp only [Prerelease_eq, pure_bind]
  rw [ht, hu, he, ha, hb, hp]
  simp only [ok_bind]
  have hq : t = u ↔ text v = text o := by rw [str_eq, ht', hu']
  by_cases h1 : t = u
  · rw [ite_eq_left h1, Res_text (hq.mp h1)]; exact Std.triple_of fun _ => ⟨0, rfl, rfl⟩
  rw [ite_eq_right h1]
  by_cases h2 : v.segments.data = o.segments.data
  · rw [ite_eq_left (he'.mpr h2), Res_pre (mt hq.mpr h1) h2]
    by_cases h3 : v.pre = default <;> by_cases h4 : o.pre = default <;> simp [h3, h4]
    all_goals exact Std.triple_of fun _ => ⟨_, rfl, rfl⟩
  rw [ite_eq_right (mt he'.mp h2), Res_seg (mt hq.mpr h1) h2]
  have hz : v.segments.data.size < 2 ^ 57 ∧ o.segments.data.size < 2 ^ 57 := by
    have := hv.1; have := ho.1; omega
  clear ht hu he ha hb hp hv ho ht' hu' he' hq h1 h2
  revert hz
  generalize v.segments = a
  generalize o.segments = b
  intro hz
  simp only [swapG (J := SegLoop a b)]
  vcgen [allZero_spec]
  norm
  all_goals try simp only [pred_lt, lt_len, Slice.toInt_len, Slice.size] at *
  all_goals first
    | exact SegLoop.init
    | exact Int.le_refl _
    | (rename SegLoop _ _ true _ => hL
       first
       | (rename _ = some _ => hr; subst hr; exact hL.got)
       | (rename _ = none => hr; subst hr; exact hL.zero))
    | (rename _ ∧ SegLoop _ _ false _ => hL
       have hp := hL.2.at
       first
       | omega
       | (rw [succ hp.2.1 (by omega)]; omega)
       | exact SegLoop.other (by omega) (by simp [Tri])
       | exact hL.2.break (by omega)
       | exact hL.2.stop (by omega)
       | exact hL.2.step (by omega) (by omega) hz.1 ‹_›
       | exact hL.2.found (by omega) ‹_› (ite_eq_left ‹_›).symm
       | exact hL.2.found (by omega) ‹_› (ite_eq_right ‹_›).symm)
    | trace_state

/-! ## The order laws

`IsCmp`, `lex` and `ltCmp` are the same as in corpus/blang-semver. -/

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
    unfold version.lex; split
    · exact hd.range x y
    · exact hc.range x y
  neg x y := by
    unfold version.lex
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

theorem isCmp_string : IsCmp (ltCmp (α := GoString)) :=
  isCmp_ltCmp (fun x => List.lt_irrefl (α := UInt8) x.data.toList)
    (fun _ _ _ h h' => List.lt_trans (α := UInt8) h h')
    (fun x y h h' => GoString.ext'
      (List.le_antisymm (α := UInt8) (as := x.data.toList) (bs := y.data.toList) h' h))

theorem isCmp_nat : IsCmp (ltCmp (α := Nat)) :=
  isCmp_ltCmp (fun x => Nat.lt_irrefl x) (fun _ _ _ => Nat.lt_trans) (fun x y h h' => by omega)

theorem isCmp_int64 : IsCmp (ltCmp (α := Int64)) := by
  refine isCmp_ltCmp (fun x => ?_) (fun x y z => ?_) (fun x y => ?_) <;>
    simp only [Int64.lt_iff_toInt_lt, ← Int64.toInt_inj] <;> omega

theorem ltCmp_zero {α : Type} [DecidableEq α] [LT α] [DecidableLT α] {x y : α} (h : ltCmp x y = 0) : x = y := by
  unfold ltCmp at h
  split at h
  · assumption
  · split at h <;> exact absurd h (by decide)

/-! ## The class of versions -/

/-- A number: the decimal text of an `int64` that is not negative, so digits
with no leading zero, below 2^63. -/
def Num (p : GoString) : Prop := ∃ k : Int64, 0 ≤ k.toInt ∧ p = Strconv.itoa k

/-- A word: it starts with a letter. -/
def Word (p : GoString) : Prop :=
  ∃ c l, p.data.toList = c :: l ∧ ((65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122))

/-- The versions on which `Compare` is an order: `n` segments, none negative,
and no prerelease, or one with a number or a word before the first dot, and
only numbers after it. -/
structure Ordered (n : Nat) (v : Version) : Prop where
  count : v.segments.data.size = n
  nonneg : ∀ x ∈ v.segments.data.toList, 0 ≤ x.toInt
  plus : (43 : UInt8) ∉ v.pre.data.toList
  pre : v.pre = default ∨ ∃ p ps, parts v.pre = p :: ps ∧ (Num p ∨ Word p) ∧ ∀ q ∈ ps, Num q

/-! ## A total comparison that agrees with `comparePart` -/

theorem Num.parse {k : Int64} (h : 0 ≤ k.toInt) : Strconv.parseInt (Strconv.itoa k) 10 64 = (k, none) := by
  rw [← Strconv.formatInt_ten]; exact (Strconv.formatInt_spec k 10 (by decide)).2

theorem itoa_ne (k : Int64) : Strconv.itoa k ≠ default := by
  intro h
  have := Strconv.itoa_data k
  rw [h] at this
  have h2 := (Strconv.natDigits_spec k.toInt.natAbs).1
  split at this
  · cases this
  · exact h2 this.symm

theorem Word.ne {p : GoString} (h : Word p) : p ≠ default := by
  rintro rfl; obtain ⟨c, l, h, _⟩ := h; cases h

theorem Word.parse {p : GoString} (h : Word p) : (Strconv.parseInt p 10 64).1 = 0 ∧ (Strconv.parseInt p 10 64).2.isSome = true := by
  obtain ⟨c, l, h, hc⟩ := h
  have h1 : c ≠ 43 := by rintro rfl; revert hc; decide
  have h2 : c ≠ 45 := by rintro rfl; revert hc; decide
  have h3 : 10 ≤ Strconv.digitVal c := by 
    unfold Strconv.digitVal
    split
    · omega
    · split
      · omega
      · split <;> omega
  have h4 : Strconv.parseUintCore (c :: l) 10 64 = .error .syntax := by
    simp [Strconv.parseUintCore, Strconv.parseDigits, Strconv.bitsOf, h3]
  unfold Strconv.parseInt Strconv.parseIntWith
  rw [h]
  simp [Strconv.signOf, h1, h2, h4, Strconv.numError, Strconv.NumError.toErr]

def rank (p : GoString) : Nat := if p = default then 0 else if (Strconv.parseInt p 10 64).2.isSome then 2 else 1
def val (p : GoString) : Int64 := if (Strconv.parseInt p 10 64).2.isSome then 0 else (Strconv.parseInt p 10 64).1

/-- The empty part, then the numbers by value, then the words by their bytes. -/
def partOrd : GoString → GoString → Int64 :=
  lex (fun a b => ltCmp (rank a) (rank b)) (lex (fun a b => ltCmp (val a) (val b)) (ltCmp (α := GoString)))

theorem isCmp_partOrd : IsCmp partOrd := (isCmp_nat.on rank).lex ((isCmp_int64.on val).lex isCmp_string)

theorem partOrd_zero {a b : GoString} (h : partOrd a b = 0) : a = b := by
  unfold partOrd version.lex at h
  split at h
  · split at h
    · exact ltCmp_zero h
    · exact absurd h ‹_›
  · exact absurd h ‹_›

/-- The pairs of parts that `Compare` can meet in the class. -/
theorem partCmp_ord {a b : GoString} (ha : a = default ∨ Num a ∨ Word a) (hb : b = default ∨ Num b ∨ Word b)
    (h1 : a = default → ¬ Word b) (h2 : b = default → ¬ Word a) : partCmp a b = partOrd a b := by
  by_cases hab : a = b
  · subst hab; rw [isCmp_partOrd.refl]; simp [partCmp]
  rcases ha with rfl | ⟨k, hk, rfl⟩ | ha
  · rcases hb with rfl | ⟨m, hm, rfl⟩ | hb
    · exact absurd rfl hab
    · have n1 := itoa_ne m
      simp [partCmp, partOrd, version.lex, rank, n1, n1.symm, Num.parse hm, ltCmp]
    · exact absurd hb (h1 rfl)
  · have n1 := itoa_ne k
    rcases hb with rfl | ⟨m, hm, rfl⟩ | hb
    · simp [partCmp, partOrd, version.lex, rank, n1, Num.parse hk, ltCmp]
    · have n2 := itoa_ne m
      have : k ≠ m := fun h => hab (by rw [h])
      simp [partCmp, partOrd, version.lex, rank, val, n1, n2, Num.parse hk, Num.parse hm, ltCmp, this, hab]
      split <;> simp_all
    · have n2 := hb.ne
      have ⟨p1, p2⟩ := hb.parse
      simp [partCmp, partOrd, version.lex, rank, n1, n2, Num.parse hk, p2, ltCmp, hab]
  · have n1 := ha.ne
    have ⟨p1, p2⟩ := ha.parse
    rcases hb with rfl | ⟨m, hm, rfl⟩ | hb
    · exact absurd ha (h2 rfl)
    · have n2 := itoa_ne m
      simp [partCmp, partOrd, version.lex, rank, n1, n2, Num.parse hm, p2, ltCmp, hab]
    · have n2 := hb.ne
      have ⟨q1, q2⟩ := hb.parse
      simp [partCmp, partOrd, version.lex, rank, val, n1, n2, p1, p2, q1, q2, ltCmp, hab]

/-! ## Lists of parts, and of segments -/

theorem firstNZ_congr {f g : Nat → Int64} (n : Nat) : ∀ i, (∀ k, i ≤ k → k < i + n → f k = g k) → firstNZ f i n = firstNZ g i n := by
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i h
    rw [firstNZ, firstNZ, h i (by omega) (by omega), ih (i + 1) (fun k h1 h2 => h k (by omega) (by omega))]

theorem firstNZ_zero {f : Nat → Int64} (n : Nat) : ∀ i, firstNZ f i n = 0 ↔ ∀ k, i ≤ k → k < i + n → f k = 0 := by
  induction n with
  | zero => intro i; simp [firstNZ]; intro k _ _; omega
  | succ n ih =>
    intro i
    rw [firstNZ]
    by_cases h : f i = 0
    · rw [ite_eq_right (by simp [h]), ih]
      constructor
      · intro h2 k h3 h4
        by_cases hk : k = i
        · rw [hk]; exact h
        · exact h2 k (by omega) (by omega)
      · intro h2 k h3 h4; exact h2 k (by omega) (by omega)
    · rw [ite_eq_left h]
      exact ⟨fun h2 => absurd h2 h, fun h2 => h2 i (by omega) (by omega)⟩

theorem firstNZ_more {f : Nat → Int64} (n m : Nat) (h : n ≤ m) (h0 : ∀ k, n ≤ k → f k = 0) : ∀ i, firstNZ f i (n - i) = firstNZ f i (m - i) := by
  intro i
  induction hd : n - i generalizing i with
  | zero =>
    symm
    exact (firstNZ_zero _ _).mpr fun k h1 h2 => h0 k (by omega)
  | succ d ih =>
    rw [show m - i = (m - (i + 1)) + 1 by omega, firstNZ, firstNZ]
    rw [ih (i + 1) (by omega)]

/-- The first place that differs, for keys that depend on the place. -/
theorem isCmp_firstNZ {α β : Type} {c : β → β → Int64} (hc : IsCmp c) (key : α → Nat → β) (n : Nat) :
    ∀ i, IsCmp fun x y => firstNZ (fun k => c (key x k) (key y k)) i n := by
  induction n with
  | zero => intro i; exact ⟨fun _ _ => .inr (.inl rfl), fun _ _ => (by simp [firstNZ]), fun _ _ _ _ _ => by simp [firstNZ]⟩
  | succ n ih =>
    intro i
    have h := (hc.on fun x => key x i).lex (ih (i + 1))
    have e : (fun x y => firstNZ (fun k => c (key x k) (key y k)) i (n + 1)) =
        lex (fun x y => c (key x i) (key y i)) (fun x y => firstNZ (fun k => c (key x k) (key y k)) (i + 1) n) := by
      funext x y
      rw [firstNZ, version.lex]
      by_cases h : c (key x i) (key y i) = 0 <;> simp [h]
    rw [e]; exact h

/-- The order of two prereleases that are not empty, for texts of at most `N` parts. -/
def preOrd (N : Nat) (v o : GoString) : Int64 :=
  firstNZ (fun i => partOrd (partAt (parts v) i) (partAt (parts o) i)) 0 N

theorem isCmp_preOrd (N : Nat) : IsCmp (preOrd N) := isCmp_firstNZ isCmp_partOrd (fun v i => partAt (parts v) i) N 0

/-- The prereleases of the class. -/
def Pre (v : GoString) : Prop := ∃ p ps, parts v = p :: ps ∧ (Num p ∨ Word p) ∧ ∀ q ∈ ps, Num q

theorem Num.ne {p : GoString} (h : Num p) : p ≠ default := by obtain ⟨k, _, rfl⟩ := h; exact itoa_ne k

theorem partAt_ge {l : List GoString} {i : Nat} (h : l.length ≤ i) : partAt l i = default := by
  rw [partAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem partAt_mem {l : List GoString} {i : Nat} (h : i < l.length) : partAt l i ∈ l := by
  rw [partAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem Pre.zero {v : GoString} (h : Pre v) : Num (partAt (parts v) 0) ∨ Word (partAt (parts v) 0) := by
  obtain ⟨p, ps, h, hp, _⟩ := h; rw [h]; exact hp

theorem Pre.later {v : GoString} (h : Pre v) {i : Nat} (hi : 0 < i) : partAt (parts v) i = default ∨ Num (partAt (parts v) i) := by
  obtain ⟨p, ps, h, _, hq⟩ := h
  rw [h]
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have e : partAt (p :: ps) (j + 1) = partAt ps j := rfl
  rw [e]
  by_cases hj : j < ps.length
  · exact .inr (hq _ (partAt_mem hj))
  · exact .inl (partAt_ge (by omega))

theorem Pre.any {v : GoString} (h : Pre v) (i : Nat) :
    partAt (parts v) i = default ∨ Num (partAt (parts v) i) ∨ Word (partAt (parts v) i) := by
  by_cases hi : i = 0
  · subst hi; exact .inr h.zero
  · exact (h.later (by omega)).imp id .inl

theorem Num.notWord {p : GoString} (h : Num p) : ¬ Word p := by
  intro hw
  obtain ⟨k, hk, rfl⟩ := h
  have := hw.parse.2
  rw [Num.parse hk] at this; cases this

theorem Pre.agree {v o : GoString} (hv : Pre v) (ho : Pre o) (i : Nat) :
    partCmp (partAt (parts v) i) (partAt (parts o) i) = partOrd (partAt (parts v) i) (partAt (parts o) i) := by
  have key : ∀ {x y : GoString}, Pre x → Pre y → partAt (parts x) i = default → ¬ Word (partAt (parts y) i) := by
    intro x y hx hy h
    by_cases hi : i = 0
    · subst hi
      rcases hx.zero with h2 | h2
      · exact absurd h h2.ne
      · exact absurd h h2.ne
    · rcases hy.later (by omega : 0 < i) with h2 | h2
      · exact fun hw => hw.ne h2
      · exact h2.notWord
  exact partCmp_ord (hv.any i) (ho.any i) (key hv ho) (key ho hv)

theorem preCmp_ord {v o : GoString} (hv : Pre v) (ho : Pre o) (N : Nat) (h1 : (parts v).length ≤ N) (h2 : (parts o).length ≤ N) :
    preCmp v o = preOrd N v o := by
  unfold preCmp
  split
  · rename_i h; subst h; exact ((isCmp_preOrd N).refl v).symm
  · unfold preOrd
    rw [firstNZ_congr _ 0 (fun k _ _ => hv.agree ho k)]
    refine firstNZ_more (max (parts v).length (parts o).length) N (by omega) (fun k hk => ?_) 0
    rw [partAt_ge (by omega), partAt_ge (by omega)]
    exact isCmp_partOrd.refl _

theorem parts_inj {v o : GoString} (h : parts v = parts o) : v = o := by
  apply GoString.ext'
  rw [← (Strings.split_spec v dot).reassemble, ← (Strings.split_spec o dot).reassemble]
  exact congrArg (fun l => Strings.joinBytes l dot) h

theorem Pre.mem {v : GoString} (h : Pre v) {q : GoString} (hq : q ∈ parts v) : q ≠ default := by
  obtain ⟨p, ps, h, hp, hn⟩ := h
  rw [h] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp.elim Num.ne Word.ne
  · exact (hn _ hq).ne

theorem preOrd_zero {v o : GoString} (hv : Pre v) (ho : Pre o) (N : Nat) (h1 : (parts v).length ≤ N) (h2 : (parts o).length ≤ N)
    (h : preOrd N v o = 0) : v = o := by
  have h3 : ∀ k, k < N → partAt (parts v) k = partAt (parts o) k :=
    fun k hk => partOrd_zero ((firstNZ_zero _ _).mp h k (by omega) (by omega))
  have h4 : ∀ k, partAt (parts v) k = partAt (parts o) k := by
    intro k
    by_cases hk : k < N
    · exact h3 k hk
    · rw [partAt_ge (by omega), partAt_ge (by omega)]
  have key : ∀ {x y : GoString}, Pre x → (∀ k, partAt (parts x) k = partAt (parts y) k) → (parts x).length ≤ (parts y).length := by
    intro x y hx he
    apply Nat.le_of_not_lt
    intro hl
    exact hx.mem (partAt_mem hl) ((he _).trans (partAt_ge (Nat.le_refl _)))
  have hl : (parts v).length = (parts o).length := Nat.le_antisymm (key hv h4) (key ho fun k => (h4 k).symm)
  apply parts_inj
  apply List.ext_getElem hl
  intro k hk hk'
  have := h4 k
  simpa [partAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] using this

/-! ## The order of versions -/

theorem segCmp_eq (x y : Int64) : segCmp x y = ltCmp x y := by
  unfold segCmp ltCmp
  by_cases h : x = y
  · simp [h]
  · simp only [h, ite_false]
    have h' : ¬ x.toInt = y.toInt := fun e => h (Int64.toInt_inj.mp e)
    by_cases h1 : x < y
    · have h2 : ¬ y < x := by rw [Int64.lt_iff_toInt_lt] at *; omega
      simp [h1, h2]
    · have h2 : y < x := by rw [Int64.lt_iff_toInt_lt] at *; omega
      simp [h1, h2]

/-- The order of the segments. -/
def segOrd (n : Nat) (v o : Version) : Int64 := firstNZ (seg2 v.segments o.segments) 0 n

theorem isCmp_segOrd (n : Nat) : IsCmp (segOrd n) := by
  have h := isCmp_firstNZ isCmp_int64 (fun (v : Version) i => v.segments.data[i]!) n 0
  have e : (segOrd n) = fun x y => firstNZ (fun k => ltCmp x.segments.data[k]! y.segments.data[k]!) 0 n := by
    funext x y
    exact firstNZ_congr n 0 fun k _ _ => segCmp_eq _ _
  rw [e]; exact h

/-- A version with no prerelease comes after the versions that have one. -/
def hasPre (v : Version) : Nat := if v.pre = default then 1 else 0

/-- The order of the versions of the class with `n` segments, for prereleases of at most `N` parts. -/
def verOrd (n N : Nat) : Version → Version → Int64 :=
  lex (segOrd n) (lex (fun v o => ltCmp (hasPre v) (hasPre o)) (fun v o => preOrd N v.pre o.pre))

theorem isCmp_verOrd (n N : Nat) : IsCmp (verOrd n N) :=
  (isCmp_segOrd n).lex ((isCmp_nat.on hasPre).lex ((isCmp_preOrd N).on fun v : Version => v.pre))

theorem segOrd_zero {n : Nat} {v o : Version} (hv : v.segments.data.size = n) (ho : o.segments.data.size = n) :
    segOrd n v o = 0 ↔ v.segments.data = o.segments.data := by
  constructor
  · intro h
    apply Array.ext (hv.trans ho.symm)
    intro k hk hk'
    have := (firstNZ_zero _ _).mp h k (by omega) (by omega)
    rw [seg2, segCmp_eq] at this
    have := ltCmp_zero this
    rwa [getElem!_pos v.segments.data k hk, getElem!_pos o.segments.data k hk'] at this
  · intro h
    refine (firstNZ_zero _ _).mpr fun k _ _ => ?_
    rw [seg2, h, segCmp, ite_eq_left rfl]

/-! ## The text of a version of the class gives its segments and prerelease -/

theorem takeWhile_app {α : Type} (p : α → Bool) (a b : List α) (ha : ∀ x ∈ a, p x = true) (hb : ∀ x, b.head? = some x → p x = false) :
    (a ++ b).takeWhile p = a ∧ (a ++ b).dropWhile p = b := by
  induction a with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, rfl⟩
    | cons x b => have := hb x rfl; simp [this]
  | cons x a ih =>
    have hx := ha x (by simp)
    have := ih (fun y hy => ha y (by simp [hy]))
    simp [hx, this]

theorem app_inj {α : Type} (p : α → Bool) {a a' b b' : List α} (ha : ∀ x ∈ a, p x = true) (ha' : ∀ x ∈ a', p x = true)
    (hb : ∀ x, b.head? = some x → p x = false) (hb' : ∀ x, b'.head? = some x → p x = false) (h : a ++ b = a' ++ b') : a = a' ∧ b = b' := by
  have h1 := takeWhile_app p a b ha hb
  have h2 := takeWhile_app p a' b' ha' hb'
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- A digit. -/
def dig (c : UInt8) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

theorem itoa_digits {k : Int64} (h : 0 ≤ k.toInt) : ∀ c ∈ (Strconv.itoa k).data.toList, dig c = true := by
  rw [Strconv.itoa_data, ite_eq_right (by omega)]
  intro c hc
  obtain ⟨h1, h2⟩ := (Strconv.natDigits_spec k.toInt.natAbs).2.1 c hc
  unfold Strconv.digitVal at h1
  have : c.toNat ≤ 57 := by
    split at h1
    · omega
    · split at h1
      · omega
      · split at h1 <;> omega
  simp [dig, h2, this]

theorem itoa_inj {k m : Int64} (hk : 0 ≤ k.toInt) (hm : 0 ≤ m.toInt)
    (h : (Strconv.itoa k).data.toList = (Strconv.itoa m).data.toList) : k = m := by
  have := Num.parse hk
  rw [GoString.ext' h, Num.parse hm] at this
  exact (Prod.mk.inj this).1.symm

/-- The rest of the segments, each after a dot. -/
def dots (t : List Int64) : List UInt8 := t.flatMap fun x => 46 :: (Strconv.itoa x).data.toList

theorem dots_head (t : List Int64) : ∀ x, (dots t).head? = some x → dig x = false := by
  cases t with
  | nil => intro x h; cases h
  | cons a t => intro x h; simp [dots] at h; subst h; decide

theorem dots_inj : ∀ (t u : List Int64), (∀ x ∈ t, 0 ≤ x.toInt) → (∀ x ∈ u, 0 ≤ x.toInt) → dots t = dots u → t = u
  | [], [], _, _, _ => rfl
  | [], b :: u, _, _, h => by simp [dots] at h
  | a :: t, [], _, _, h => by simp [dots] at h
  | a :: t, b :: u, ht, hu, h => by
    have h' : (Strconv.itoa a).data.toList ++ dots t = (Strconv.itoa b).data.toList ++ dots u := by
      simpa [dots] using h
    have ha := ht a (by simp)
    have hb := hu b (by simp)
    obtain ⟨h1, h2⟩ := app_inj dig (itoa_digits ha) (itoa_digits hb) (dots_head t) (dots_head u) h'
    rw [itoa_inj ha hb h1, dots_inj t u (fun x hx => ht x (by simp [hx])) (fun x hx => hu x (by simp [hx])) h2]

theorem segText_inj {t u : List Int64} (ht : ∀ x ∈ t, 0 ≤ x.toInt) (hu : ∀ x ∈ u, 0 ≤ x.toInt) (h : segText t = segText u) : t = u := by
  have ne : ∀ k : Int64, (Strconv.itoa k).data.toList ≠ [] := by
    intro k hk
    exact itoa_ne k (GoString.ext' hk)
  cases t with
  | nil =>
    cases u with
    | nil => rfl
    | cons b u => exact absurd (List.append_eq_nil_iff.mp h.symm).1 (ne b)
  | cons a t =>
    cases u with
    | nil => exact absurd (List.append_eq_nil_iff.mp h).1 (ne a)
    | cons b u =>
      apply dots_inj _ _ ht hu
      simpa [dots, segText] using h

/-- A byte of the segments. -/
def segByte (c : UInt8) : Bool := dig c || c == 46

theorem segText_bytes {t : List Int64} (ht : ∀ x ∈ t, 0 ≤ x.toInt) : ∀ c ∈ segText t, segByte c = true := by
  intro c hc
  cases t with
  | nil => cases hc
  | cons a t =>
    rcases List.mem_append.mp hc with hc | hc
    · simp [segByte, itoa_digits (ht a (by simp)) c hc]
    · obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp hc
      rcases List.mem_cons.mp hc with rfl | hc
      · decide
      · simp [segByte, itoa_digits (ht x (by simp [hx])) c hc]

theorem text_inj {n m : Nat} {v o : Version} (hv : Ordered n v) (ho : Ordered m o) (h : text v = text o) :
    v.segments.data = o.segments.data ∧ v.pre = o.pre := by
  let tl := fun (v : Version) => (if v.pre = default then [] else 45 :: v.pre.data.toList) ++
    (if v.metadata = default then [] else 43 :: v.metadata.data.toList)
  have hh : ∀ v x, (tl v).head? = some x → segByte x = false := by
    intro v x hx
    simp only [tl] at hx
    split at hx
    · split at hx
      · cases hx
      · simp at hx; subst hx; decide
    · simp at hx; subst hx; decide
  have h' : segText v.segments.data.toList ++ tl v = segText o.segments.data.toList ++ tl o := by
    simpa [text, tl, List.append_assoc] using h
  obtain ⟨h1, h2⟩ := app_inj segByte (segText_bytes hv.nonneg) (segText_bytes ho.nonneg) (hh v) (hh o) h'
  refine ⟨Array.toList_inj.mp (segText_inj hv.nonneg ho.nonneg h1), ?_⟩
  let q := fun (v : Version) => if v.pre = default then [] else 45 :: v.pre.data.toList
  let mt := fun (v : Version) => if v.metadata = default then [] else 43 :: v.metadata.data.toList
  have hq : ∀ v : Version, (43 : UInt8) ∉ v.pre.data.toList → ∀ x ∈ q v, (x != 43) = true := by
    intro v hv x hx
    simp only [q] at hx
    split at hx
    · cases hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · decide
      · have : x ≠ 43 := fun e => hv (e ▸ hx)
        simpa using this
  have hm : ∀ v x, (mt v).head? = some x → (x != 43) = false := by
    intro v x hx
    simp only [mt] at hx
    split at hx
    · cases hx
    · simp at hx; subst hx; decide
  have h3 := (app_inj (fun x => x != 43) (hq v hv.plus) (hq o ho.plus) (hm v) (hm o) (show q v ++ mt v = q o ++ mt o from h2)).1
  simp only [q] at h3
  by_cases a : v.pre = default <;> by_cases b : o.pre = default <;> simp only [a, b, ite_true, ite_false] at h3
  · rw [a, b]
  · cases h3
  · cases h3
  · exact GoString.ext' (List.cons.inj h3).2

/-- What `Compare` gives in the class is the order. -/
theorem Res_ord {n N : Nat} {v o : Version} {r : Int64} (hv : Ordered n v) (ho : Ordered n o)
    (h1 : (parts v.pre).length ≤ N) (h2 : (parts o.pre).length ≤ N) (h : Res v o r) : r = verOrd n N v o := by
  have same : v.segments.data = o.segments.data → v.pre = o.pre → verOrd n N v o = 0 := by
    intro a b
    rw [verOrd, version.lex, ite_eq_left ((segOrd_zero hv.count ho.count).mpr a), version.lex,
      show hasPre v = hasPre o by rw [hasPre, hasPre, b], isCmp_nat.refl, ite_eq_left rfl, b]
    exact (isCmp_preOrd N).refl _
  by_cases ht : text v = text o
  · rw [Res_text ht] at h
    obtain ⟨a, b⟩ := text_inj hv ho ht
    rw [h, same a b]
  · by_cases hs : v.segments.data = o.segments.data
    · rw [Res_pre ht hs] at h
      rw [verOrd, version.lex, ite_eq_left ((segOrd_zero hv.count ho.count).mpr hs), version.lex, h]
      by_cases a : v.pre = default <;> by_cases b : o.pre = default
      · simp [a, b, hasPre, ltCmp, (isCmp_preOrd N).refl]
      · simp [a, b, hasPre, ltCmp]
      · simp [a, b, hasPre, ltCmp]
      · have pv := hv.pre.resolve_left a
        have po := ho.pre.resolve_left b
        simp only [a, b, hasPre, ltCmp, ite_false, and_self, ite_true]
        exact preCmp_ord pv po N h1 h2
    · rw [Res_seg ht hs] at h
      have h3 := h.2 (hv.count.trans ho.count.symm)
      rw [hv.count] at h3
      rw [verOrd, version.lex, ite_eq_right (mt (segOrd_zero hv.count ho.count).mp hs)]
      exact h3

theorem verOrd_zero {n N : Nat} {v o : Version} (hv : Ordered n v) (ho : Ordered n o)
    (h1 : (parts v.pre).length ≤ N) (h2 : (parts o.pre).length ≤ N) (h : verOrd n N v o = 0) :
    v.segments.data = o.segments.data ∧ v.pre = o.pre := by
  rw [verOrd, version.lex] at h
  split at h
  · rename_i hs
    refine ⟨(segOrd_zero hv.count ho.count).mp hs, ?_⟩
    rw [version.lex] at h
    split at h
    · rename_i hp
      have hp := ltCmp_zero hp
      by_cases a : v.pre = default <;> by_cases b : o.pre = default <;> simp [hasPre, a, b] at hp
      · rw [a, b]
      · exact preOrd_zero (hv.pre.resolve_left a) (ho.pre.resolve_left b) N h1 h2 h
    · exact absurd h ‹_›
  · exact absurd h ‹_›

/-! ## The headline theorems -/

/-- For two versions that are not nil, with at most 2^56 segments, a prerelease
of at most 2^60 bytes and metadata of at most 2^60 bytes (`Small`), `Compare`
does not panic, it ends, and it gives -1, 0 or 1. -/
theorem Compare_returns (v o : Version) (hv : Small v) (ho : Small o) :
    ∃ r, Version.Compare (some v) (some o) = .ok r ∧ (r = -1 ∨ r = 0 ∨ r = 1) := by
  obtain ⟨r, h, hr⟩ := GoM.ok_of_triple (Compare_spec v o hv ho) trivial
  refine ⟨r, h, ?_⟩
  by_cases ht : text v = text o
  · rw [Res_text ht] at hr; exact .inr (.inl hr)
  · by_cases hs : v.segments.data = o.segments.data
    · rw [Res_pre ht hs] at hr
      rw [hr]
      split
      · simp
      · split
        · simp
        · split
          · simp
          · unfold preCmp
            split
            · simp
            · have : ∀ n i, firstNZ (fun i => partCmp (partAt (parts v.pre) i) (partAt (parts o.pre) i)) i n = -1 ∨
                  firstNZ (fun i => partCmp (partAt (parts v.pre) i) (partAt (parts o.pre) i)) i n = 0 ∨
                  firstNZ (fun i => partCmp (partAt (parts v.pre) i) (partAt (parts o.pre) i)) i n = 1 := by
                intro n
                induction n with
                | zero => intro i; exact .inr (.inl rfl)
                | succ n ih => intro i; rw [firstNZ]; split; exact partCmp_range _ _; exact ih _
              exact this _ _
    · rw [Res_seg ht hs] at hr; exact hr.1

/-- `Compare` on the class is one comparison function: it is an order. -/
theorem Compare_order (n : Nat) (a b c : Version) (ha : Ordered n a) (hb : Ordered n b) (hc : Ordered n c)
    (sa : Small a) (sb : Small b) (sc : Small c) :
    ∃ x y z t, Version.Compare (some a) (some b) = .ok x ∧ Version.Compare (some b) (some a) = .ok y ∧
      Version.Compare (some b) (some c) = .ok z ∧ Version.Compare (some a) (some c) = .ok t ∧
      -- the two ways round agree
      y = -x ∧
      -- 0 only for the same segments and the same prerelease
      (x = 0 ↔ a.segments = b.segments ∧ a.pre = b.pre) ∧
      -- transitive
      (x ≤ 0 → z ≤ 0 → t ≤ 0) := by
  let N := (parts a.pre).length + (parts b.pre).length + (parts c.pre).length
  have get : ∀ v o : Version, Ordered n v → Ordered n o → Small v → Small o → (parts v.pre).length ≤ N → (parts o.pre).length ≤ N →
      Version.Compare (some v) (some o) = .ok (verOrd n N v o) := by
    intro v o hv ho sv so h1 h2
    obtain ⟨r, h, hr⟩ := GoM.ok_of_triple (Compare_spec v o sv so) trivial
    rw [h, Res_ord hv ho h1 h2 hr]
  have la : (parts a.pre).length ≤ N := by omega
  have lb : (parts b.pre).length ≤ N := by omega
  have lc : (parts c.pre).length ≤ N := by omega
  have ic := isCmp_verOrd n N
  refine ⟨_, _, _, _, get a b ha hb sa sb la lb, get b a hb ha sb sa lb la, get b c hb hc sb sc lb lc, get a c ha hc sa sc la lc,
    ic.neg a b, ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨h1, h2⟩ := verOrd_zero ha hb la lb h
      refine ⟨?_, h2⟩
      cases hx : a.segments; cases hy : b.segments; simp_all
    · rintro ⟨h1, h2⟩
      have h3 : text a = text b ∨ ¬ text a = text b := Classical.em _
      rw [verOrd, version.lex, ite_eq_left ((segOrd_zero ha.count hb.count).mpr (by rw [h1])), version.lex,
        show hasPre a = hasPre b by rw [hasPre, hasPre, h2], isCmp_nat.refl, ite_eq_left rfl, h2]
      exact (isCmp_preOrd N).refl _
  · have le : ∀ x y, verOrd n N x y ≤ 0 ↔ verOrd n N x y ≠ 1 := by
      intro x y
      rcases ic.range x y with h | h | h <;> rw [h] <;> decide
    rw [le, le, le]
    exact ic.trans a b c

/-! ## The contracts -/

theorem weaken {α : Type} {P : Prop} {x : GoM α} {Q : α → Prop} (h : P → ⦃ True ⦄ x ⦃ Q ⦄) : ⦃ P ⦄ x ⦃ fun _ => True ⦄ := by
  apply Std.triple_of
  intro hp
  obtain ⟨r, hr, _⟩ := GoM.ok_of_triple (h hp) trivial
  exact ⟨r, hr, trivial⟩

theorem small {v : Version} (h : ((v.segments.size : Int) ≤ 72057594037927936 ∧ (v.pre.size : Int) ≤ 1152921504606846976) ∧
    (v.metadata.size : Int) ≤ 1152921504606846976) : Small v :=
  ⟨Int.ofNat_le.mp h.1.1, Int.ofNat_le.mp h.1.2, Int.ofNat_le.mp h.2⟩

theorem Version.bytes.correct : Version.bytes.spec := by
  intro v
  cases v with
  | none => exact ⟨fun h => absurd rfl h.1⟩
  | some v => exact weaken fun h => bytes_spec v (small h.2)
go_spec Version.bytes.correct

theorem Version.String.correct : Version.String.spec := by
  intro v
  cases v with
  | none => exact ⟨fun h => absurd rfl h.1⟩
  | some v => exact weaken fun h => String_spec v (small h.2)
go_spec Version.String.correct

theorem Version.Segments64.correct : Version.Segments64.spec := by
  intro v
  cases v with
  | none => exact ⟨fun h => absurd rfl h⟩
  | some v => exact weaken fun _ => Segments64_spec v
go_spec Version.Segments64.correct

theorem Version.equalSegments.correct : Version.equalSegments.spec := by
  intro v other
  cases v with
  | none => exact ⟨fun h => absurd rfl h.1⟩
  | some v =>
    cases other with
    | none => exact ⟨fun h => absurd rfl h.2⟩
    | some o => exact weaken fun _ => equalSegments_spec v o
go_spec Version.equalSegments.correct

theorem Version.Prerelease.correct : Version.Prerelease.spec := by
  intro v
  go_verify [Version.Prerelease]
go_spec Version.Prerelease.correct

theorem comparePart.correct : comparePart.spec := fun a b =>
  Std.triple_of fun _ => ⟨partCmp a b, comparePart_eq a b, by
    rcases partCmp_range a b with h | h | h <;> rw [h] <;> decide⟩
go_spec comparePart.correct

theorem comparePrereleases.correct : comparePrereleases.spec := fun v other =>
  weaken fun h => comparePrereleases_spec v other (Int.ofNat_le.mp h.1) (Int.ofNat_le.mp h.2)
go_spec comparePrereleases.correct

theorem allZero.correct : allZero.spec := allZero_spec
go_spec allZero.correct

theorem Version.Compare.correct : Version.Compare.spec := by
  intro v other
  cases v with
  | none => exact ⟨fun h => absurd rfl h.1.1⟩
  | some v =>
    cases other with
    | none => exact ⟨fun h => absurd rfl h.1.2⟩
    | some o =>
      apply Std.triple_of
      intro h
      obtain ⟨r, hr, h1⟩ := Compare_returns v o (small h.2.1) (small h.2.2)
      exact ⟨r, hr, by rcases h1 with h | h | h <;> rw [h] <;> decide⟩
go_spec Version.Compare.correct

theorem prereleaseCheck.correct : prereleaseCheck.spec := by
  intro v c
  go_verify [prereleaseCheck]
go_spec prereleaseCheck.correct

theorem constraintGreaterThan.correct : constraintGreaterThan.spec := by
  intro v c
  go_verify [constraintGreaterThan]
go_spec constraintGreaterThan.correct

theorem constraintLessThan.correct : constraintLessThan.spec := by
  intro v c
  go_verify [constraintLessThan]
go_spec constraintLessThan.correct

theorem constraintGreaterThanEqual.correct : constraintGreaterThanEqual.spec := by
  intro v c
  go_verify [constraintGreaterThanEqual]
go_spec constraintGreaterThanEqual.correct

theorem constraintLessThanEqual.correct : constraintLessThanEqual.spec := by
  intro v c
  go_verify [constraintLessThanEqual]
go_spec constraintLessThanEqual.correct

theorem Version.LessThan.correct : Version.LessThan.spec := by
  intro v o
  go_verify [Version.LessThan]
go_spec Version.LessThan.correct

theorem MustConstraints.correct : MustConstraints.spec := by
  intro c err
  go_verify [MustConstraints]
go_spec MustConstraints.correct

theorem Constraint.Check.correct : Constraint.Check.spec := fun _ _ => GoM.triple_true _
go_spec Constraint.Check.correct

theorem Constraints.Len.correct : Constraints.Len.spec := by
  intro cs
  go_verify [Constraints.Len]
go_spec Constraints.Len.correct

theorem Constraints.Less.correct : Constraints.Less.spec := fun _ _ _ => GoM.triple_true _
go_spec Constraints.Less.correct

theorem Constraints.Swap.correct : Constraints.Swap.spec := fun _ _ _ => GoM.triple_true _
go_spec Constraints.Swap.correct

theorem Constraint.String.correct : Constraint.String.spec := by
  intro c
  go_verify [Constraint.String]
go_spec Constraint.String.correct

theorem Constraints.String.correct : Constraints.String.spec := fun _ => GoM.triple_true _
go_spec Constraints.String.correct

theorem Constraint.Prerelease.correct : Constraint.Prerelease.spec := by
  intro c
  go_verify [Constraint.Prerelease]
go_spec Constraint.Prerelease.correct

theorem Must.correct : Must.spec := by
  intro v err
  go_verify [Must]
go_spec Must.correct

theorem Version.GreaterThan.correct : Version.GreaterThan.spec := by
  intro v o
  go_verify [Version.GreaterThan]
go_spec Version.GreaterThan.correct

theorem Version.GreaterThanOrEqual.correct : Version.GreaterThanOrEqual.spec := by
  intro v o
  go_verify [Version.GreaterThanOrEqual]
go_spec Version.GreaterThanOrEqual.correct

theorem Version.LessThanOrEqual.correct : Version.LessThanOrEqual.spec := by
  intro v o
  go_verify [Version.LessThanOrEqual]
go_spec Version.LessThanOrEqual.correct

theorem Version.Metadata.correct : Version.Metadata.spec := by
  intro v
  go_verify [Version.Metadata]
go_spec Version.Metadata.correct

theorem swapS (l : Lean.Loop) (init : Slice Int64 × Int64) (f : Unit → _ → GoM (ForInStep _)) (I J : Bool → _ → Prop) (m : _ → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk J) m := rfl

theorem Version.Segments.correct : Version.Segments.spec := by
  intro v
  cases v with
  | none => exact ⟨fun h => absurd rfl h⟩
  | some v =>
    unfold Version.Segments
    simp only [get_some, pure_bind]
    simp only [swapS (J := fun _ x => 0 ≤ x.2.toInt ∧ x.2.toInt ≤ v.segments.data.size ∧ x.1.data.size = v.segments.data.size)]
    vcgen
    norm
    all_goals try simp only [lt_len] at *
    all_goals first
      | trivial
      | omega
      | exact Int.natCast_nonneg _
      | (rename_i i _ _ _ _ _ _ _
         have hz := v.segments.size_lt
         have e := succ (i := i) (by omega) (by omega)
         omega)
go_spec Version.Segments.correct

theorem Version.Original.correct : Version.Original.spec := by
  intro v
  go_verify [Version.Original]
go_spec Version.Original.correct

theorem Version.Prefix.correct : Version.Prefix.spec := by
  intro v
  go_verify [Version.Prefix]
go_spec Version.Prefix.correct

theorem Version.MarshalText.correct : Version.MarshalText.spec := by
  intro v
  go_verify [Version.MarshalText]
go_spec Version.MarshalText.correct

theorem Version.Value.correct : Version.Value.spec := by
  intro v
  go_verify [Version.Value]
go_spec Version.Value.correct

theorem Collection.Len.correct : Collection.Len.spec := by
  intro v
  go_verify [Collection.Len]
go_spec Collection.Len.correct

theorem Collection.Less.correct : Collection.Less.spec := fun _ _ _ => GoM.triple_true _
go_spec Collection.Less.correct

theorem Collection.Swap.correct : Collection.Swap.spec := fun _ _ _ => GoM.triple_true _
go_spec Collection.Swap.correct

end version
