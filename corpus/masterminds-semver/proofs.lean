/-
Proofs of the contracts of package semver, and the headline theorems of the
go2lean corpus (`corpus/masterminds-semver`): `compare_refl`,
`compare_antisymm`, `compare_trans` and `NewVersion_valid`.
-/
import semver_gen

open Go2Lean Std.WP

namespace semver
open Strconv (digitVal digitsValue isNumeral)

def IsDigit (c : UInt8) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

theorem digitVal_digit {c : UInt8} (h : IsDigit c) : digitVal c = c.toNat - 48 := by
  unfold digitVal
  exact ite_eq_left h

theorem dv_cons (n : Nat) (c : UInt8) (l : List UInt8) :
    digitsValue 10 n (c :: l) = digitsValue 10 (n * 10 + digitVal c) l := rfl

theorem value_cons (n : Nat) (l : List UInt8) (h : ∀ c ∈ l, IsDigit c) :
    digitsValue 10 n l = n * 10 ^ l.length + digitsValue 10 0 l ∧ digitsValue 10 0 l < 10 ^ l.length := by
  induction l generalizing n with
  | nil => simp [digitsValue]
  | cons c l ih =>
    have hl := fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hc := h c (by simp)
    have hv := digitVal_digit hc
    have hd : digitVal c < 10 := by unfold IsDigit at hc; omega
    simp only [dv_cons, List.length_cons, Nat.pow_succ]
    rw [(ih (n * 10 + digitVal c) hl).1, (ih (0 * 10 + digitVal c) hl).1]
    have hlt := (ih 0 hl).2
    generalize digitsValue 10 0 l = v at *
    generalize 10 ^ l.length = p at *
    constructor
    · grind
    · have := Nat.mul_le_mul_right p (show digitVal c ≤ 9 by omega)
      rw [Nat.zero_mul, Nat.zero_add]
      omega

theorem value_inj_len (a b : List UInt8) (ha : ∀ c ∈ a, IsDigit c) (hb : ∀ c ∈ b, IsDigit c)
    (hl : a.length = b.length) (h : digitsValue 10 0 a = digitsValue 10 0 b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons c a ih =>
    cases b with
    | nil => simp at hl
    | cons d b =>
      have ha' := fun c hc => ha c (List.mem_cons_of_mem _ hc)
      have hb' := fun c hc => hb c (List.mem_cons_of_mem _ hc)
      have hc := ha c (by simp)
      have hd := hb d (by simp)
      have hl' : a.length = b.length := by simpa using hl
      have vc := digitVal_digit hc
      have vd := digitVal_digit hd
      simp only [dv_cons] at h
      have h1 := value_cons (0 * 10 + digitVal c) a ha'
      have h2 := value_cons (0 * 10 + digitVal d) b hb'
      rw [h1.1, h2.1, hl'] at h
      have l1 := h1.2
      have l2 := h2.2
      rw [hl'] at l1
      have e : digitVal c = digitVal d := by
        have pos : 0 < 10 ^ b.length := Nat.pow_pos (by decide)
        have := congrArg (· / 10 ^ b.length) h
        simp only [Nat.zero_mul, Nat.zero_add] at this
        rwa [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt l1, Nat.add_comm (_ * _),
          Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt l2, Nat.zero_add, Nat.zero_add] at this
      have ecd : c = d := by
        apply UInt8.toNat_inj.mp; unfold IsDigit at hc hd; omega
      rw [e] at h
      rw [ecd, ih b ha' hb' hl' (by omega)]

/-- No leading zero, as the package asks of a numeric identifier. -/
def NoZero (l : List UInt8) : Prop := 1 < l.length → l.head? ≠ some 48

theorem value_pos {l : List UInt8} (h : ∀ c ∈ l, IsDigit c) (hz : NoZero l) (h1 : 1 < l.length) :
    10 ^ (l.length - 1) ≤ digitsValue 10 0 l := by
  cases l with
  | nil => simp at h1
  | cons c l =>
    have hc := h c (by simp)
    have hv := digitVal_digit hc
    have h48 : c.toNat ≠ 48 := fun e => hz h1 (by
      have : c = 48 := UInt8.toNat_inj.mp e
      simp [this])
    simp only [dv_cons, List.length_cons, Nat.add_sub_cancel]
    rw [(value_cons _ l fun c hc => h c (List.mem_cons_of_mem _ hc)).1]
    have := Nat.mul_le_mul_right (10 ^ l.length) (show 1 ≤ 0 * 10 + digitVal c by unfold IsDigit at hc; omega)
    omega

theorem len_le {a b : List UInt8} (ha : ∀ c ∈ a, IsDigit c) (hb : ∀ c ∈ b, IsDigit c)
    (za : NoZero a) (hb1 : b ≠ []) (h : digitsValue 10 0 a = digitsValue 10 0 b) : a.length ≤ b.length := by
  apply Decidable.byContradiction
  intro hn
  have : 0 < b.length := List.length_pos_iff.mpr hb1
  have h1 := value_pos ha za (by omega)
  have h2 := (value_cons 0 b hb).2
  have h3 : 10 ^ b.length ≤ 10 ^ (a.length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- A number has one text with no leading zero. -/
theorem value_inj {a b : List UInt8} (ha : ∀ c ∈ a, IsDigit c) (hb : ∀ c ∈ b, IsDigit c)
    (za : NoZero a) (zb : NoZero b) (a1 : a ≠ []) (b1 : b ≠ [])
    (h : digitsValue 10 0 a = digitsValue 10 0 b) : a = b :=
  value_inj_len a b ha hb (Nat.le_antisymm (len_le ha hb za b1 h) (len_le hb ha zb a1 h.symm)) h

/-! ## Comparison functions (as in corpus/blang-semver) -/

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

/-- Compare two classes of identifiers. -/
def natCmp (a b : Nat) : Int64 := if a = b then 0 else if b < a then 1 else -1

theorem isCmp_nat : IsCmp natCmp where
  range x y := by unfold natCmp; (repeat' split) <;> simp
  neg x y := by unfold natCmp; (repeat' split) <;> first | rfl | omega
  trans x y z := by unfold natCmp; (repeat' split) <;> first | omega | simp

/-! ## One identifier -/

/-- `strconv.ParseUint` reads `s`: it is a number less than 2^64. -/
def num? (s : GoString) : Bool := (Strconv.parseUint s 10 64).2.isNone
def num (s : GoString) : UInt64 := (Strconv.parseUint s 10 64).1

/-- 0 for no identifier, 1 for a number, 2 for a text. -/
def cls (s : GoString) : Nat := if s = default then 0 else if num? s then 1 else 2

/-- What `comparePrePart` returns: nothing before a number before a text, then
the number or the text. -/
def partCmp : GoString → GoString → Int64 :=
  lex (fun s o => natCmp (cls s) (cls o))
    (lex (fun s o => ltCmp (if cls s = 1 then num s else 0) (if cls o = 1 then num o else 0))
      (fun s o => ltCmp (if cls s = 1 then default else s) (if cls o = 1 then default else o)))

theorem isCmp_partCmp : IsCmp partCmp :=
  (isCmp_nat.on cls).lex ((isCmp_uint.on _).lex (isCmp_string.on _))

/-- Two identifiers that are one number are one text. -/
def Canon (s o : GoString) : Prop := cls s = 1 → cls o = 1 → num s = num o → s = o

theorem comparePrePart_eq (s o : GoString) (h : Canon s o) :
    comparePrePart s o = pure (partCmp s o) := by
  by_cases e : s = o
  · subst e; rw [isCmp_partCmp.refl]; unfold comparePrePart; simp
  have hs : s = default → cls s = 0 := fun h => by simp [cls, h]
  have ho : o = default → cls o = 0 := fun h => by simp [cls, h]
  have hs' : ¬ s = default → cls s = if num? s then 1 else 2 := fun h => by simp [cls, h]
  have ho' : ¬ o = default → cls o = if num? o then 1 else 2 := fun h => by simp [cls, h]
  have ns : (Strconv.parseUint s 10 64).2.isSome = !num? s := by unfold num?; cases (Strconv.parseUint s 10 64).2 <;> rfl
  have no : (Strconv.parseUint o 10 64).2.isSome = !num? o := by unfold num?; cases (Strconv.parseUint o 10 64).2 <;> rfl
  unfold comparePrePart Std.strconvParseUint partCmp lex Canon at *
  simp only [pure_bind, ns, no, e, ite_false]
  by_cases s0 : s = default
  · by_cases o0 : o = default
    · exact absurd (s0.trans o0.symm) e
    · rw [hs s0, ho' o0]
      cases num? o <;> simp [s0, o0, natCmp]
  · by_cases o0 : o = default
    · rw [hs' s0, ho o0]
      cases num? s <;> simp [s0, o0, natCmp]
    · rw [hs' s0, ho' o0] at h ⊢
      cases a : num? s <;> cases b : num? o <;> simp [s0, o0, natCmp, a, b, ltCmp, e] at h ⊢
      · split <;> rfl
      · have : ¬ num s = num o := fun x => h x
        simp only [this, ite_false]
        show (if num o < num s then _ else _) = _
        split <;> rfl

/-! ## The list of identifiers

`comparePrerelease` puts "" in the place of an identifier that is missing. -/

/-- The first `n` identifiers. -/
def partsCmpN : Nat → List GoString → List GoString → Int64
  | 0, _, _ => 0
  | n + 1, x, y =>
    if partCmp (x.headD default) (y.headD default) = 0 then partsCmpN n x.tail y.tail
    else partCmp (x.headD default) (y.headD default)

theorem isCmp_partsCmpN (n : Nat) : IsCmp (partsCmpN n) := by
  induction n with
  | zero => exact ⟨fun _ _ => .inr (.inl rfl), fun _ _ => by unfold partsCmpN; decide, fun _ _ _ h _ => h⟩
  | succ n ih =>
    exact (isCmp_partCmp.on (·.headD default)).lex (ih.on List.tail)

/-- More identifiers than there are change nothing. -/
theorem partsCmpN_succ (n : Nat) (x y : List GoString) (hx : x.length ≤ n) (hy : y.length ≤ n) :
    partsCmpN (n + 1) x y = partsCmpN n x y := by
  induction n generalizing x y with
  | zero =>
    have hx := List.length_eq_zero_iff.mp (Nat.le_zero.mp hx)
    have hy := List.length_eq_zero_iff.mp (Nat.le_zero.mp hy)
    subst hx; subst hy
    show (if partCmp default default = 0 then (0 : Int64) else partCmp default default) = 0
    rw [isCmp_partCmp.refl]; rfl
  | succ n ih =>
    rw [partsCmpN, ih x.tail y.tail (by simp; omega) (by simp; omega)]
    rfl

theorem partsCmpN_add (n k : Nat) (x y : List GoString) (hx : x.length ≤ n) (hy : y.length ≤ n) :
    partsCmpN (n + k) x y = partsCmpN n x y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, partsCmpN_succ _ _ _ (by omega) (by omega), ih]

/-- What `comparePrerelease` returns for two lists of identifiers. -/
def partsCmp (x y : List GoString) : Int64 := partsCmpN (max x.length y.length) x y

theorem partsCmp_eq (n : Nat) (x y : List GoString) (hx : x.length ≤ n) (hy : y.length ≤ n) :
    partsCmp x y = partsCmpN n x y := by
  have := partsCmpN_add (max x.length y.length) (n - max x.length y.length) x y (by omega) (by omega)
  rw [show max x.length y.length + (n - max x.length y.length) = n by omega] at this
  exact this.symm

theorem isCmp_partsCmp : IsCmp partsCmp where
  range x y := (isCmp_partsCmpN _).range x y
  neg x y := by
    unfold partsCmp; rw [Nat.max_comm y.length]; exact (isCmp_partsCmpN _).neg x y
  trans x y z := by
    let n := x.length + y.length + z.length
    rw [partsCmp_eq n x y (by omega) (by omega), partsCmp_eq n y z (by omega) (by omega),
      partsCmp_eq n x z (by omega) (by omega)]
    exact (isCmp_partsCmpN n).trans x y z

/-- The identifiers of a prerelease. -/
def parts (p : GoString) : List GoString := Strings.split p (GoString.ofList [46])

theorem comparePrePart_spec (s o : GoString) :
    ⦃ Canon s o ⦄ comparePrePart s o ⦃ fun r => r = partCmp s o ⦄ :=
  Std.triple_of fun h => ⟨_, comparePrePart_eq s o h, rfl⟩

theorem inv_swap {β : Type} (l : Lean.Loop) (init : β) (f : Unit → β → GoM (ForInStep β))
    (I J : Bool → β → Prop) (m : β → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk J) m := rfl

theorem split_parts (p : GoString) (h : p.data.size + 1 < 2 ^ 63) :
    ∃ r : Slice GoString, Std.stringsSplit p (GoString.ofList [46]) = pure r ∧ r.data.toList = parts p := by
  have hl := Strings.length_split p (GoString.ofList [46])
  have : (Strings.split p (GoString.ofList [46])).length < 2 ^ 63 := by
    have : p.size = p.data.size := rfl
    omega
  exact ⟨_, by unfold Std.stringsSplit; rw [dite_eq_left this], rfl⟩

/-- What the loop has found when it has compared `i` identifiers and returned
nothing. -/
def Inv (x y : List GoString) (i : Int64) : Prop :=
  0 ≤ i.toInt ∧ i.toInt ≤ (max x.length y.length : Nat) ∧
    partsCmpN (max x.length y.length - i.toInt.toNat) (x.drop i.toInt.toNat) (y.drop i.toInt.toNat) = partsCmp x y

theorem Inv.zero (x y : List GoString) : Inv x y 0 := by
  have : (0 : Int64).toInt = 0 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp only [this] <;> first | omega | rfl

theorem Inv.done {x y : List GoString} {i : Int64} (h : Inv x y i)
    (hd : ¬ i.toInt < (max x.length y.length : Nat)) : partsCmp x y = 0 := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [← h2, show max x.length y.length - i.toInt.toNat = 0 by omega]; rfl

theorem len_toInt {α : Type} (s : Slice α) : s.len.toInt = (s.data.size : Int) := by go_norm

/-- The identifier at `i`, or "". -/
def at? (x : List GoString) (i : Int64) : GoString := (x.drop i.toInt.toNat).headD default

theorem Inv.turn {x y : List GoString} {i : Int64} (h : Inv x y i)
    (hi : i.toInt < (max x.length y.length : Nat)) (hb : max x.length y.length < 2 ^ 63) :
    (i + 1).toInt = i.toInt + 1 ∧
      (partCmp (at? x i) (at? y i) = 0 → Inv x y (i + 1)) ∧
      (partCmp (at? x i) (at? y i) ≠ 0 → partsCmp x y = partCmp (at? x i) (at? y i)) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hs : (i + 1).toInt = i.toInt + 1 := by
    rw [Int64.toInt_add, show (1 : Int64).toInt = 1 from rfl]
    apply Int.bmod_eq_of_le <;> omega
  rw [show max x.length y.length - i.toInt.toNat = (max x.length y.length - (i.toInt.toNat + 1)) + 1 by omega,
    partsCmpN, List.tail_drop, List.tail_drop] at h2
  refine ⟨hs, fun hc => ⟨by omega, by omega, ?_⟩, fun hc => ?_⟩
  · unfold at? at hc
    rw [hc, ite_eq_left rfl] at h2
    rw [hs, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega]; exact h2
  · unfold at? at hc ⊢
    rw [ite_eq_right hc] at h2; exact h2.symm

theorem at?_get {s : Slice GoString} {i : Int64} (h0 : 0 ≤ i.toInt) (hi : i.toInt < (s.data.size : Int)) :
    at? s.data.toList i = s.data[i.toInt.toNat]! := by
  have : i.toInt.toNat < s.data.size := by omega
  unfold at?
  rw [List.drop_eq_getElem_cons (by simpa using this), getElem!_pos s.data _ this]; simp

theorem at?_none {s : Slice GoString} {i : Int64} (h0 : 0 ≤ i.toInt) (hi : ¬ i.toInt < (s.data.size : Int)) :
    at? s.data.toList i = default := by
  unfold at?
  rw [List.drop_eq_nil_iff.mpr (by rw [Array.length_toList]; omega)]; rfl

theorem canon_at {x y : List GoString} (hc : ∀ a ∈ x, ∀ b ∈ y, Canon a b) (i : Int64) :
    Canon (at? x i) (at? y i) := by
  have key : ∀ l : List GoString, at? l i = default ∨ at? l i ∈ l := fun l => by
    unfold at?
    cases h : l.drop i.toInt.toNat with
    | nil => exact .inl rfl
    | cons a r => exact .inr (List.mem_of_mem_drop (by rw [h]; simp))
  have d : cls default = 0 := by simp [cls]
  intro h1 h2
  rcases key x with hx | hx
  · rw [hx, d] at h1; omega
  · rcases key y with hy | hy
    · rw [hy, d] at h2; omega
    · exact hc _ hx _ hy h1 h2

theorem Inv.canon {x y : List GoString} {i : Int64} (_ : Inv x y i)
    (hc : ∀ a ∈ x, ∀ b ∈ y, Canon a b) : Canon (at? x i) (at? y i) := canon_at hc i

theorem comparePrerelease_spec (v o : GoString) (hv : v.data.size + 1 < 2 ^ 63) (ho : o.data.size + 1 < 2 ^ 63)
    (hc : ∀ a ∈ parts v, ∀ b ∈ parts o, Canon a b) :
    ⦃ True ⦄ comparePrerelease v o ⦃ fun r => r = partsCmp (parts v) (parts o) ⦄ := by
  obtain ⟨sp, h1, h2⟩ := split_parts v hv
  obtain ⟨op, h3, h4⟩ := split_parts o ho
  unfold comparePrerelease
  rw [h1, h3, pure_bind, pure_bind, ← h2, ← h4]
  rw [← h2, ← h4] at hc
  have s1 := sp.size_lt
  have s2 := op.size_lt
  simp only [inv_swap _ _ _ _ (fun done (q : Option Int64 × Int64) =>
    (q.1 = none → Inv sp.data.toList op.data.toList q.2 ∧
      (done = true → ¬ q.2.toInt < (max sp.data.toList.length op.data.toList.length : Nat))) ∧
    (q.1 ≠ none → done = true ∧ q.1 = some (partsCmp sp.data.toList op.data.toList)))]
  vcgen [comparePrePart_spec]
  all_goals simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure,
    Lean.Order.CompleteLattice.ofProp_prop_eq, Int64.lt_iff_toInt_lt, len_toInt,
    Go2Lean.natCast_eq_cast, Decidable.not_not, Array.length_toList] at *
  case vc1 | vc45 => exact Inv.zero _ _
  case vc2 | vc46 =>
    rename _ = some _ => hr
    rename (_ = none → _) ∧ _ => inv
    have := (inv.2 (by simp [hr])).2
    rw [hr, Option.some.injEq] at this; exact this
  case vc3 | vc47 =>
    rename _ = none => hr
    rename (_ = none → _) ∧ _ => inv
    obtain ⟨h, hd⟩ := inv.1 hr
    exact (h.done (by simp only [Array.length_toList]; exact hd trivial)).symm
  all_goals
    rename _ ∧ (_ = none → _) ∧ _ => inv
    obtain ⟨hm, i1, i2⟩ := inv
    have hret := Decidable.byContradiction fun h => absurd (i2 h).1 (by decide)
    have hI := (i1 hret).1
    have h0 := hI.1
  -- The loop ends: `i` is the longer length.
  case vc42 | vc86 => exact hI
  case vc43 | vc87 => omega
  case vc44 | vc88 => exact absurd hret ‹_›
  all_goals
    have T := hI.turn (by simp only [Array.length_toList]; omega) (by simp only [Array.length_toList]; omega)
    have C := hI.canon hc
    try first
      | rw [at?_get (s := sp) h0 (by omega)] at T C
      | rw [at?_none (s := sp) h0 (by omega)] at T C
    try first
      | rw [at?_get (s := op) h0 (by omega)] at T C
      | rw [at?_none (s := op) h0 (by omega)] at T C
    first
      | exact C
      | exact h0
      | omega
      | exact T.2.1 ‹_›
      | exact congrArg some (T.2.2 ‹_›).symm
      | exact hI
      | exact absurd hret ‹_›
      | contradiction

/-! ## `Compare` -/

theorem compareSegment_eq (v o : UInt64) : compareSegment v o = pure (ltCmp v o) := by
  unfold compareSegment ltCmp
  by_cases h : v = o
  · subst h; simp
  · by_cases h' : o < v
    · have : ¬ v < o := fun h'' => by rw [UInt64.lt_iff_toNat_lt] at h' h''; omega
      simp [h, h', this]
    · have : v < o := by rw [UInt64.lt_iff_toNat_lt] at h' ⊢; rw [← UInt64.toNat_inj] at h; omega
      simp [h, h', this]

/-- What `Compare` returns. -/
def verCmp : Version → Version → Int64 :=
  lex (fun a b => ltCmp a.major b.major) (lex (fun a b => ltCmp a.minor b.minor)
    (lex (fun a b => ltCmp a.patch b.patch)
      (lex (fun a b => boolCmp (a.pre ≠ default) (b.pre ≠ default))
        (fun a b => partsCmp (parts a.pre) (parts b.pre)))))

theorem isCmp_verCmp : IsCmp verCmp :=
  (isCmp_uint.on Version.major).lex ((isCmp_uint.on Version.minor).lex ((isCmp_uint.on Version.patch).lex
    ((isCmp_bool.on (fun v : Version => decide (v.pre ≠ default))).lex
      (isCmp_partsCmp.on (fun v : Version => parts v.pre)))))

theorem Compare_eq (v o : Version) (hv : v.pre.data.size + 1 < 2 ^ 63) (ho : o.pre.data.size + 1 < 2 ^ 63)
    (hc : ∀ a ∈ parts v.pre, ∀ b ∈ parts o.pre, Canon a b) :
    Version.Compare (some v) (some o) = pure (verCmp v o) := by
  obtain ⟨r, hr, rfl⟩ := GoM.ok_of_triple (comparePrerelease_spec v.pre o.pre hv ho hc) trivial
  unfold Version.Compare Version.Major Version.Minor Version.Patch Version.Prerelease verCmp lex Ptr.get
  simp only [pure_bind, compareSegment_eq, hr]
  by_cases h1 : ltCmp v.major o.major = 0
  · by_cases h2 : ltCmp v.minor o.minor = 0
    · by_cases h3 : ltCmp v.patch o.patch = 0
      · by_cases a : v.pre = default <;> by_cases b : o.pre = default <;>
          simp [h1, h2, h3, a, b, boolCmp, isCmp_partsCmp.refl] <;> rfl
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

/-! ## What `validatePrerelease` accepts -/

theorem num_canon {s : GoString} (h : cls s = 1) :
    s.data.toList ≠ [] ∧ (∀ c ∈ s.data.toList, IsDigit c) ∧
      digitsValue 10 0 s.data.toList = (num s).toNat := by
  have hn : num? s = true := by
    unfold cls at h
    split at h
    · omega
    · split at h
      · assumption
      · omega
  have he : (Strconv.parseUint s 10 64).2 = none := by unfold num? at hn; simpa using hn
  have sp := Strconv.parseUint_spec s 10 64 (by decide) (by decide)
  have h10 : (10 : Int64).toInt.toNat = 10 := by decide
  rw [h10] at sp
  have hv := sp.2.1 he
  have hnum := (sp.1.mp he).1
  unfold isNumeral at hnum
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq] at hnum
  refine ⟨hnum.1, fun c hc => ?_, hv.symm⟩
  exact (Strconv.digitVal_lt_ten c).mp (hnum.2 c hc)

/-- Two valid identifiers that are one number are one text. -/
theorem canon_of_noZero {a b : GoString} (ha : cls a = 1 → NoZero a.data.toList)
    (hb : cls b = 1 → NoZero b.data.toList) : Canon a b := by
  intro h1 h2 h
  obtain ⟨a1, a2, a3⟩ := num_canon h1
  obtain ⟨b1, b2, b3⟩ := num_canon h2
  exact GoString.ext' (value_inj a2 b2 (ha h1) (hb h2) a1 b1 (by rw [a3, b3, h]))

theorem runesFrom_ascii (b : Array UInt8) (h : ∀ j (hj : j < b.size), b[j].toNat < 128) (i : Nat) :
    GoString.runesFrom b i =
      (List.range' i (b.size - i)).map fun j => (j, Int32.ofNat (b[j]!).toNat) := by
  rw [GoString.runesFrom]
  split
  · rename_i hi
    have hd := GoString.decodeAt_ascii b i hi (h i hi)
    rw [hd]
    show _ :: GoString.runesFrom b (i + 1) = _
    rw [runesFrom_ascii b h (i + 1), show b.size - i = (b.size - (i + 1)) + 1 by omega,
      List.range'_succ, List.map_cons, getElem!_pos b i hi]
  · rename_i hi
    rw [show b.size - i = 0 by omega]; rfl
termination_by b.size - i

/-- The bytes "0123456789". -/
abbrev nums : GoString := GoString.ofList [48, 49, 50, 51, 52, 53, 54, 55, 56, 57]

theorem contains_digit : ∀ n < 58, 48 ≤ n →
    Std.stringsContainsRune nums (Int32.ofNat n) = pure true := by
  intro n h1 h2
  have : ∀ n < 58, 48 ≤ n → decide (0 ≤ (Strings.indexRuneGo nums (Int32.ofNat n)).toInt) = true := by
    decide +kernel
  exact congrArg pure (this n h1 h2)

theorem containsOnly_num (s set : GoString) :
    ⦃ True ⦄ containsOnly s set ⦃ fun r => set = nums → cls s = 1 → r = true ⦄ := by
  apply Std.triple_of
  intro _
  have hf : ∀ r : Int32, GoM.Returns (do return !(← Std.stringsContainsRune set r)) := fun r => ⟨_, rfl⟩
  obtain ⟨r, hr, hb, -, hp⟩ := GoM.ok_of_triple (Std.stringsIndexFunc_spec s _) hf
  refine ⟨_, by unfold containsOnly; rw [hr]; rfl, fun hset h => ?_⟩
  subst hset
  obtain ⟨-, hd, -⟩ := num_canon h
  have neg : ¬ 0 ≤ r.toInt := fun h0 => by
    obtain ⟨c, hc, hv, -⟩ := hp h0
    have asc : ∀ j (hj : j < s.data.size), IsDigit s.data[j] := fun j hj => hd _ (by simp)
    unfold GoString.runes at hc
    rw [runesFrom_ascii s.data (fun j hj => by have := asc j hj; unfold IsDigit at this; omega) 0] at hc
    simp only [List.map_map, List.mem_map, List.mem_range'_1] at hc
    obtain ⟨j, hj, he⟩ := hc
    have hj' : j < s.data.size := by omega
    have hdj := asc j hj'
    have := congrArg Prod.snd he
    simp only [Function.comp_apply, getElem!_pos s.data j hj'] at this
    subst this
    unfold IsDigit at hdj
    rw [contains_digit _ (by omega) hdj.1] at hv
    revert hv; simp
  have : r = -1 := by rw [← Int64.toInt_inj, show (-1 : Int64).toInt = -1 from rfl]; omega
  simp [this]

theorem toInt_succ {i : Int64} {n : Nat} (h0 : 0 ≤ i.toInt) (h : i.toInt < (n : Int)) (hn : n < 2 ^ 63) :
    (i + 1).toInt = i.toInt + 1 := by
  rw [Int64.toInt_add, show (1 : Int64).toInt = 1 from rfl]
  apply Int.bmod_eq_of_le <;> omega

theorem upto_succ {P : Nat → Prop} {i : Int64} (h0 : 0 ≤ i.toInt) (e : (i + 1).toInt = i.toInt + 1)
    (h : ∀ k, k < i.toInt.toNat → P k) (new : P i.toInt.toNat) : ∀ k, k < (i + 1).toInt.toNat → P k := by
  intro k hk
  by_cases hk' : k < i.toInt.toNat
  · exact h k hk'
  · rw [show k = i.toInt.toNat by omega]; exact new

theorem noZero_of_first {s : GoString} (h : ¬ decide (s.data[(Int64.toInt 0).toNat]! = 48) = true) :
    NoZero s.data.toList := by
  intro hl hh
  have h0 : 0 < s.data.size := by rw [Array.length_toList] at hl; omega
  apply h
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hh
  rw [decide_eq_true_eq, show (Int64.toInt 0).toNat = 0 from rfl, getElem!_pos s.data 0 h0]
  simpa using hh

theorem noZero_of_short {s : GoString} (h : ¬ Int64.toInt 1 < Int64.toInt s.len) : NoZero s.data.toList := by
  intro hl
  have h1 : (1 : Int64).toInt = 1 := rfl
  have h2 : s.len.toInt = (s.data.size : Int) := GoString.toInt_len s
  rw [Array.length_toList] at hl
  omega

theorem sent : ErrInvalidPrerelease ≠ none ∧ ErrSegmentStartsZero ≠ none := by
  constructor <;> simp [ErrInvalidPrerelease, ErrSegmentStartsZero]

theorem validatePrerelease_spec (p : GoString) :
    ⦃ p.data.size + 1 < 2 ^ 63 ⦄ validatePrerelease p
    ⦃ fun r => r = none → ∀ a ∈ parts p, cls a = 1 → NoZero a.data.toList ⦄ := by
  apply Std.triple_of
  intro hp
  obtain ⟨ps, h1, h2⟩ := split_parts p hp
  refine GoM.ok_of_triple (P := True) ?_ trivial
  unfold validatePrerelease
  rw [h1, pure_bind, ← h2]
  have s1 := ps.size_lt
  simp only [inv_swap _ _ _ _ (fun done (q : Option (Option Go2Lean.Err) × Int64) =>
    0 ≤ q.2.toInt ∧ q.2.toInt ≤ (ps.data.size : Int) ∧
    (q.1 = none → (∀ k : Nat, k < q.2.toInt.toNat → cls ps.data[k]! = 1 → NoZero (ps.data[k]!).data.toList) ∧
      (done = true → ¬ q.2.toInt < (ps.data.size : Int))) ∧
    (∀ r, q.1 = some r → done = true ∧ r ≠ none))]
  vcgen [containsOnly_num]
  all_goals try simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure,
    Lean.Order.CompleteLattice.ofProp_prop_eq, Int64.lt_iff_toInt_lt, len_toInt,
    Go2Lean.natCast_eq_cast] at *
  all_goals try contradiction
  case vc1 => decide
  case vc2 => show (0 : Int) ≤ _; omega
  -- After the loop.
  case vc6 =>
    rename 0 ≤ _ ∧ _ => inv
    exact absurd ‹_ = none› (inv.2.2.2 _ ‹_›).2
  case vc7 =>
    rename 0 ≤ _ ∧ _ => inv
    rename _ ∈ ps.data.toList => hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have hk' : k < ps.data.size := by simpa using hk
    obtain ⟨hall, hd⟩ := inv.2.2.1 ‹_›
    have hd := hd trivial
    have := hall k (by omega)
    rw [getElem!_pos ps.data k hk'] at this
    exact this ‹_›
  -- One turn of the loop, or its end.
  all_goals
    rename _ ∧ 0 ≤ _ ∧ _ => inv
    obtain ⟨hm, h0, h1, hn, hs⟩ := inv
    have hret := Option.eq_none_iff_forall_ne_some.mpr fun r h => absurd (hs r h).1 (by decide)
    have hall := (hn hret).1
  case vc45 => exact h0
  case vc46 => exact h1
  case vc47 => exact hall _ ‹_› ‹_›
  case vc48 => assumption
  case vc49 => exact absurd (hret.symm.trans ‹_ = some _›) (by simp)
  all_goals have e := toInt_succ h0 ‹_› s1
  case vc25 => exact upto_succ (P := fun k => cls ps.data[k]! = 1 → NoZero (ps.data[k]!).data.toList) h0 e hall (fun _ => noZero_of_first ‹_›) _ ‹_› ‹_›
  case vc31 => exact upto_succ (P := fun k => cls ps.data[k]! = 1 → NoZero (ps.data[k]!).data.toList) h0 e hall (fun _ => noZero_of_short ‹_›) _ ‹_› ‹_›
  case vc42 =>
    rename True → _ => hc'
    exact upto_succ (P := fun k => cls ps.data[k]! = 1 → NoZero (ps.data[k]!).data.toList) h0 e hall
      (fun hc => absurd (hc' trivial hc) ‹_›) _ ‹_› ‹_›
  case vc15 => decide
  case vc16 =>
    rename Int64.toInt 1 < _ => hl
    rw [GoString.toInt_len, show Int64.toInt 1 = 1 from rfl] at hl
    exact Int.lt_trans (b := 1) (by decide) hl
  all_goals first
    | omega
    | (rename some ErrInvalidPrerelease = some _ => hx; intro h; exact sent.1 ((Option.some.inj hx).trans h))
    | (rename some ErrSegmentStartsZero = some _ => hx; intro h; exact sent.2 ((Option.some.inj hx).trans h))
    | exact absurd (hret.symm.trans ‹_ = some _›) (by simp)

/-! ## The headline theorems about `Compare` -/

/-- A version with no prerelease, or with one that `validatePrerelease` accepts.
The text has less than 2^63 - 1 bytes: no machine has a longer one. -/
def Valid (v : Version) : Prop :=
  v.pre.data.size + 1 < 2 ^ 63 ∧ (v.pre = default ∨ validatePrerelease v.pre = pure none)

theorem Valid.noZero {v : Version} (h : Valid v) :
    ∀ a ∈ parts v.pre, cls a = 1 → NoZero a.data.toList := by
  obtain ⟨hs, h | h⟩ := h
  · rw [h]
    have : parts default = [default] := by decide +kernel
    rw [this]
    intro a ha hc
    rw [List.mem_singleton.mp ha] at hc
    simp [cls] at hc
  · obtain ⟨r, hr, hp⟩ := GoM.ok_of_triple (validatePrerelease_spec v.pre) hs
    rw [h] at hr
    exact hp (Except.ok.inj hr).symm

theorem Compare_valid {v o : Version} (hv : Valid v) (ho : Valid o) :
    Version.Compare (some v) (some o) = pure (verCmp v o) :=
  Compare_eq v o hv.1 ho.1 fun a ha b hb => canon_of_noZero (hv.noZero a ha) (ho.noZero b hb)

/-- Reflexive. -/
theorem compare_refl (v : Version) (h : Valid v) : Version.Compare (some v) (some v) = pure 0 := by
  rw [Compare_valid h h, isCmp_verCmp.refl]

/-- `Compare` returns -1, 0 or 1, and `o.Compare(v)` is `-v.Compare(o)`. -/
theorem compare_antisymm (v o : Version) (hv : Valid v) (ho : Valid o) :
    ∃ r : Int64, (r = -1 ∨ r = 0 ∨ r = 1) ∧
      Version.Compare (some v) (some o) = pure r ∧ Version.Compare (some o) (some v) = pure (-r) :=
  ⟨verCmp v o, isCmp_verCmp.range v o, Compare_valid hv ho, by
    rw [Compare_valid ho hv, isCmp_verCmp.neg v o]⟩

/-- Transitive. -/
theorem compare_trans (a b c : Version) (ha : Valid a) (hb : Valid b) (hc : Valid c) (r s : Int64)
    (hab : Version.Compare (some a) (some b) = pure r) (hbc : Version.Compare (some b) (some c) = pure s)
    (hr : r ≤ 0) (hs : s ≤ 0) : ∃ t : Int64, Version.Compare (some a) (some c) = pure t ∧ t ≤ 0 := by
  have le : ∀ x y, verCmp x y ≤ 0 ↔ verCmp x y ≠ 1 := fun x y => by
    rcases isCmp_verCmp.range x y with e | e | e <;> rw [e] <;> decide
  rw [Compare_valid ha hb] at hab
  rw [Compare_valid hb hc] at hbc
  cases hab; cases hbc
  refine ⟨_, Compare_valid ha hc, ?_⟩
  rw [le] at hr hs ⊢
  exact isCmp_verCmp.trans a b c hr hs

/-- Without `Valid` the laws are false: the identifiers `1` and `01` are each
less than the other. -/
theorem identifiers_not_antisymm :
    comparePrePart (GoString.ofList [49]) (GoString.ofList [48, 49]) = pure (-1) ∧
      comparePrePart (GoString.ofList [48, 49]) (GoString.ofList [49]) = pure (-1) := by
  constructor <;> rfl

/-! ## `NewVersion` -/

theorem loose_groups : Go2Lean.Std.numSubexp looseVersionRegex = 9 := by decide +kernel
theorem loose_some : looseVersionRegex ≠ none := by
  intro h
  have := loose_groups
  rw [h] at this; exact absurd this (by decide)

/-- A match of the loose pattern has the whole match and its 9 groups. -/
theorem loose_match (s : GoString) :
    ⦃ True ⦄ Std.regexpFindStringSubmatch looseVersionRegex s
    ⦃ fun m => (m.data.size = 0 ∨ m.data.size = 10) ∧ ∀ k : Nat, (m.data[k]!).data.size ≤ s.data.size ⦄ := by
  apply Std.triple_of; intro _
  obtain ⟨r, hr, h, hl⟩ := GoM.ok_of_triple (Std.regexpFindStringSubmatch_spec looseVersionRegex s) loose_some
  rw [loose_groups] at h
  refine ⟨r, hr, h, fun k => ?_⟩
  have hs := s.size_lt
  by_cases hk : k < r.data.size
  · have hm : r.data[k]! ∈ r.data.toList := by rw [getElem!_pos r.data k hk]; simp
    obtain ⟨re, hre⟩ := Option.ne_none_iff_exists'.mp loose_some
    rw [hl re hre] at hm
    cases hc : Re.search re s.data 0 with
    | none => simp [hc] at hm
    | some c =>
      simp only [hc, Option.map_some, Option.getD_some, Go2Lean.Std.submatches, List.mem_map] at hm
      obtain ⟨n, -, he⟩ := hm
      rw [← he]
      split
      · simp only [Re.sub]
        show (GoString.ofBytes (s.data.extract _ _).toList).data.size ≤ _
        rw [← Array.length_toList, GoString.ofBytes_data (by
          rw [Array.length_toList, Array.size_extract]; omega), Array.length_toList, Array.size_extract]
        omega
      · exact Nat.zero_le _
  · rw [getElem!_neg r.data k hk]; exact Nat.zero_le _
theorem validatePrerelease_run (p : GoString) :
    ⦃ p.data.size + 1 < 2 ^ 63 ⦄ validatePrerelease p ⦃ fun r => validatePrerelease p = pure r ⦄ :=
  Std.triple_of fun h => let ⟨r, hr, _⟩ := GoM.ok_of_triple (validatePrerelease_spec p) h; ⟨r, hr, hr⟩

theorem containsOnly_any (s set : GoString) :
    ⦃ True ⦄ containsOnly s set ⦃ fun _ => True ⦄ :=
  Std.triple_of fun h => let ⟨r, hr, _⟩ := GoM.ok_of_triple (containsOnly_num s set) h; ⟨r, hr, trivial⟩

theorem validateMetadata_any (m : GoString) :
    ⦃ m.data.size + 1 < 2 ^ 63 ⦄ validateMetadata m ⦃ fun _ => True ⦄ := by
  vcgen [validateMetadata, containsOnly_any]
  all_goals go_zeta
  all_goals (try go_nodeep go_fn_inst)
  go_vcs

theorem parseUint_any (s : GoString) (b n : GoInt) :
    ⦃ True ⦄ Std.strconvParseUint s b n ⦃ fun _ => True ⦄ :=
  Std.triple_of fun _ => ⟨_, rfl, trivial⟩

theorem trimPrefix_any (s p : GoString) :
    ⦃ True ⦄ Std.stringsTrimPrefix s p ⦃ fun _ => True ⦄ :=
  Std.triple_of fun _ => ⟨_, rfl, trivial⟩

theorem coerceNewVersion_spec (v : GoString) (hv : v.data.size + 1 < 2 ^ 63) :
    ⦃ True ⦄ coerceNewVersion v ⦃ fun r => r.2 = none → ∃ sv, r.1 = some sv ∧ Valid sv ⦄ := by
  vcgen [coerceNewVersion, loose_match, validatePrerelease_run, validateMetadata_any, parseUint_any, trimPrefix_any,
    -Std.regexpFindStringSubmatch_spec, -Std.strconvParseUint_spec, -Std.stringsTrimPrefix_spec]
  all_goals try (go_norm <;> omega)
  all_goals try (go_norm; simp_all; done)
  all_goals
    rename (_ ∨ _) ∧ _ => hm
    have h5 := hm.2 (Int64.toInt 5).toNat
    have h8 := hm.2 (Int64.toInt 8).toNat
    go_zeta
    simp only [Option.some.injEq] at *
    subst_vars
  all_goals try (simp only [] at *; omega)
  all_goals
    refine ⟨_, rfl, by dsimp only; omega, ?_⟩
    dsimp only at *
    first
      | exact .inl (Decidable.not_not.mp (by assumption))
      | (right
         rename validatePrerelease _ = pure _ => hr
         rw [hr]
         exact congrArg pure (Option.not_isSome_iff_eq_none.mp (by assumption)))

/-- **`NewVersion` does not panic, on any string, and a version that it returns
has a valid prerelease.** The model takes the exported variable
`CoerceNewVersion` as the constant `true`, its value in the package. -/
theorem NewVersion_valid (v : GoString) :
    ∃ r, NewVersion v = pure r ∧ (r.2 = none → ∃ sv, r.1 = some sv ∧ Valid sv) := by
  unfold NewVersion
  by_cases h : v.len > 256
  · exact ⟨(none, ErrVersionTooLong), by simp [h], fun h' => absurd h' (by simp [ErrVersionTooLong])⟩
  · have hv : v.data.size + 1 < 2 ^ 63 := by
      have h' : ¬ (256 : Int64).toInt < v.len.toInt := fun e => h (Int64.lt_iff_toInt_lt.mpr e)
      rw [GoString.toInt_len, show (256 : Int64).toInt = 256 from rfl] at h'
      have : (v.size : Int) = (v.data.size : Int) := rfl
      omega
    obtain ⟨r, hr, hp⟩ := GoM.ok_of_triple (coerceNewVersion_spec v hv) trivial
    exact ⟨r, by simp [h, CoerceNewVersion, hr]; rfl, hp⟩

/-- Two versions that `NewVersion` returned compare as a total order says. -/
theorem newVersion_antisymm (s t : GoString) (a b : Version)
    (ha : NewVersion s = pure (some a, none)) (hb : NewVersion t = pure (some b, none)) :
    ∃ r : Int64, (r = -1 ∨ r = 0 ∨ r = 1) ∧
      Version.Compare (some a) (some b) = pure r ∧ Version.Compare (some b) (some a) = pure (-r) := by
  have key : ∀ (s : GoString) (a : Version), NewVersion s = pure (some a, none) → Valid a := fun s a h => by
    obtain ⟨r, hr, hp⟩ := NewVersion_valid s
    rw [h] at hr
    cases hr
    obtain ⟨sv, h1, h2⟩ := hp rfl
    cases h1; exact h2
  exact compare_antisymm a b (key s a ha) (key t b hb)

/-! ## The other contracts -/

theorem Collection.Len.correct : Collection.Len.spec := by
  intro c
  go_verify [Collection.Len]
go_spec Collection.Len.correct

theorem compareSegment.correct : compareSegment.spec := by
  intro v o
  go_verify [compareSegment]
go_spec compareSegment.correct

theorem Version.Major.correct : Version.Major.spec := by
  intro v
  go_verify [Version.Major]
go_spec Version.Major.correct

theorem Version.Minor.correct : Version.Minor.spec := by
  intro v
  go_verify [Version.Minor]
go_spec Version.Minor.correct

theorem Version.Patch.correct : Version.Patch.spec := by
  intro v
  go_verify [Version.Patch]
go_spec Version.Patch.correct

theorem Version.Prerelease.correct : Version.Prerelease.spec := by
  intro v
  go_verify [Version.Prerelease]
go_spec Version.Prerelease.correct

theorem comparePrePart.correct : comparePrePart.spec := by
  intro s o
  go_verify [comparePrePart]
go_spec comparePrePart.correct

theorem comparePrerelease.correct : comparePrerelease.spec := by
  intro v o
  go_verify [comparePrerelease]
go_spec comparePrerelease.correct

theorem Version.Compare.correct : Version.Compare.spec := by
  intro v o
  go_verify [Version.Compare]
go_spec Version.Compare.correct

theorem Version.LessThan.correct : Version.LessThan.spec := by
  intro v o
  go_verify [Version.LessThan]
go_spec Version.LessThan.correct

theorem Collection.Less.correct : Collection.Less.spec := by
  intro c i j
  go_verify [Collection.Less]
go_spec Collection.Less.correct

theorem Collection.Swap.correct : Collection.Swap.spec := by
  intro c i j
  go_verify [Collection.Swap]
go_spec Collection.Swap.correct

theorem isX.correct : isX.spec := by
  intro x
  go_verify [isX]
go_spec isX.correct

theorem containsOnly.correct : containsOnly.spec := by
  intro s set'
  apply Std.triple_of
  intro h
  obtain ⟨r, hr, -⟩ := GoM.ok_of_triple (containsOnly_num s set') trivial
  exact ⟨r, hr, trivial⟩
go_spec containsOnly.correct

theorem validatePrerelease.correct : validatePrerelease.spec := by
  intro p
  apply Std.triple_of
  intro h
  obtain ⟨r, hr, -⟩ := GoM.ok_of_triple (validatePrerelease_spec p) (by have : p.size = p.data.size := rfl; omega)
  exact ⟨r, hr, trivial⟩
go_spec validatePrerelease.correct

theorem validateMetadata.correct : validateMetadata.spec := by
  intro m
  apply Std.triple_of
  intro h
  obtain ⟨r, hr, -⟩ := GoM.ok_of_triple (validateMetadata_any m) (by have : m.size = m.data.size := rfl; omega)
  exact ⟨r, hr, trivial⟩
go_spec validateMetadata.correct

theorem coerceNewVersion.correct : coerceNewVersion.spec := by
  intro v
  apply Std.triple_of
  intro h
  obtain ⟨r, hr, -⟩ := GoM.ok_of_triple (coerceNewVersion_spec v (by have : v.size = v.data.size := rfl; omega)) trivial
  exact ⟨r, hr, trivial⟩
go_spec coerceNewVersion.correct

theorem validateVersion.correct : validateVersion.spec := by
  intro m
  exact GoM.triple_true _
go_spec validateVersion.correct

theorem NewVersion.correct : NewVersion.spec := by
  intro v
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, h⟩ := NewVersion_valid v
  refine ⟨r, hr, fun e => ?_⟩
  obtain ⟨sv, hsv, -⟩ := h e
  rw [hsv]; simp
go_spec NewVersion.correct

theorem StrictNewVersion.correct : StrictNewVersion.spec := by
  intro v
  exact GoM.triple_true _
go_spec StrictNewVersion.correct

theorem constraint.string.correct : constraint.string.spec := by
  intro c
  exact GoM.triple_true _
go_spec constraint.string.correct

theorem Constraints.String.correct : Constraints.String.spec := by
  intro cs
  exact GoM.triple_true _
go_spec Constraints.String.correct

theorem Constraints.MarshalText.correct : Constraints.MarshalText.spec := by
  intro cs
  exact GoM.triple_true _
go_spec Constraints.MarshalText.correct

theorem Version.String.correct : Version.String.spec := by
  intro v
  go_verify [Version.String]
go_spec Version.String.correct

theorem New.correct : New.spec := by
  intro major minor patch pre metadata
  go_verify [New]
go_spec New.correct

theorem MustParse.correct : MustParse.spec := by
  intro v
  exact GoM.triple_true _
go_spec MustParse.correct

theorem Version.Original.correct : Version.Original.spec := by
  intro v
  go_verify [Version.Original]
go_spec Version.Original.correct

theorem Version.Metadata.correct : Version.Metadata.spec := by
  intro v
  go_verify [Version.Metadata]
go_spec Version.Metadata.correct

theorem Version.originalVPrefix.correct : Version.originalVPrefix.spec := by
  intro v
  go_verify [Version.originalVPrefix]
go_spec Version.originalVPrefix.correct

theorem Version.IncPatch.correct : Version.IncPatch.spec := by
  intro v
  exact GoM.triple_true _
go_spec Version.IncPatch.correct

theorem Version.IncMinor.correct : Version.IncMinor.spec := by
  intro v
  exact GoM.triple_true _
go_spec Version.IncMinor.correct

theorem Version.IncMajor.correct : Version.IncMajor.spec := by
  intro v
  exact GoM.triple_true _
go_spec Version.IncMajor.correct

theorem Version.SetPrerelease.correct : Version.SetPrerelease.spec := by
  intro v prerelease
  exact GoM.triple_true _
go_spec Version.SetPrerelease.correct

theorem Version.SetMetadata.correct : Version.SetMetadata.spec := by
  intro v metadata
  exact GoM.triple_true _
go_spec Version.SetMetadata.correct

theorem Version.LessThanEqual.correct : Version.LessThanEqual.spec := by
  intro v o
  go_verify [Version.LessThanEqual]
go_spec Version.LessThanEqual.correct

theorem Version.GreaterThan.correct : Version.GreaterThan.spec := by
  intro v o
  go_verify [Version.GreaterThan]
go_spec Version.GreaterThan.correct

theorem Version.GreaterThanEqual.correct : Version.GreaterThanEqual.spec := by
  intro v o
  go_verify [Version.GreaterThanEqual]
go_spec Version.GreaterThanEqual.correct

theorem Version.UnmarshalText.correct : Version.UnmarshalText.spec := by
  intro v text
  go_verify [Version.UnmarshalText]
go_spec Version.UnmarshalText.correct

theorem Version.MarshalText.correct : Version.MarshalText.spec := by
  intro v
  go_verify [Version.MarshalText]
go_spec Version.MarshalText.correct

theorem Version.Value.correct : Version.Value.spec := by
  intro v
  go_verify [Version.Value]
go_spec Version.Value.correct

theorem Version.MarshalJSON.correct : Version.MarshalJSON.spec := by
  intro v
  exact GoM.triple_true _
go_spec Version.MarshalJSON.correct

end semver
