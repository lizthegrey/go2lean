/-
Proofs of the contracts of package godotenv, and the headline theorems of the
go2lean corpus (`corpus/joho-godotenv`).
-/
import godotenv_gen

open Go2Lean Std.WP

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace godotenv

/-! ## The one panic: a value of 2^63 bytes -/

/-- The error of the model when the text of `ReplaceAllString` or
`ReplaceAllStringFunc` would have 2^63 bytes or more. -/
def tooLong : GoError := .panic "regexp: replacement output too long"

/-- The error postcondition of the theorems here: no other error. -/
def TooLong (e : GoError) : Prop := e = tooLong

theorem triple_or {α : Type} {P : Prop} {x : GoM α} {Q : α → Prop}
    (h : P → (∃ v, x = pure v ∧ Q v) ∨ x = throw tooLong) : ⦃ P ⦄ x ⦃ Q; TooLong ⦄ := by
  by_cases hp : P
  · rcases h hp with ⟨v, rfl, hq⟩ | rfl
    · vcgen; exact hq
    · vcgen; rfl
  · exact ⟨fun h => absurd h hp⟩

theorem checked_or (bs : List UInt8) :
    (∃ v, Std.checkedReplacement bs = pure v ∧ True) ∨ Std.checkedReplacement bs = throw tooLong := by
  unfold Std.checkedReplacement
  split
  · exact .inl ⟨_, rfl, trivial⟩
  · exact .inr rfl

theorem replaceFunc_or (re : Option Regexp) (src : GoString) (f : GoString → GoM GoString)
    (hre : re ≠ none) (hf : ∀ s, (f s).Returns) :
    (∃ v, Std.regexpReplaceAllStringFunc re src f = pure v ∧ True) ∨
      Std.regexpReplaceAllStringFunc re src f = throw tooLong := by
  obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.mp hre
  have h : Re.replaceAllM r src.data (Re.replacementBytes src.data f) (src.data.size + 3) 0 0 =
      pure (Re.callbackBytes r src f) := by
    unfold Re.callbackBytes Re.replaceAll
    apply Re.replaceAllM_eq
    intro c
    let p := (Re.span c 0).getD (0, 0)
    obtain ⟨v, hv⟩ := hf (Re.sub src.data p.1 p.2)
    simp only [Re.replacementBytes, p] at *
    rw [hv]
    rfl
  have e : Std.regexpReplaceAllStringFunc (some r) src f =
      Std.checkedReplacement (Re.callbackBytes r src f) := by
    simp only [Std.regexpReplaceAllStringFunc, Std.reOrPanic, pure_bind, h]
  rw [e]; exact checked_or _

theorem replace_or (re : Option Regexp) (src repl : GoString) (hre : re ≠ none) :
    (∃ v, Std.regexpReplaceAllString re src repl = pure v ∧ True) ∨
      Std.regexpReplaceAllString re src repl = throw tooLong := by
  obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.mp hre
  exact checked_or _

/-! ## The first byte of a rune -/

theorem mem_runes {s : GoString} {r : Int64} {c : Int32} (h : (r, c) ∈ s.runes) :
    ∃ k : Nat, r.toInt = k ∧ k < s.data.size ∧ c = (GoString.decodeAt s.data k).1 := by
  have hs := s.size_lt
  have key : ∀ i, ∀ e ∈ GoString.runesFrom s.data i, e.1 < s.data.size ∧ e.2 = (GoString.decodeAt s.data e.1).1 := by
    intro i
    induction hn : s.data.size - i using Nat.strongRecOn generalizing i with
    | ind n ih =>
      intro e he
      rw [GoString.runesFrom] at he
      split at he
      · rename_i hi
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨hi, rfl⟩
        · have : 1 ≤ max (GoString.decodeAt s.data i).2 1 := Nat.le_max_right _ _
          exact ih _ (by omega) _ rfl e he
      · cases he
  obtain ⟨⟨k, c'⟩, hm, he⟩ := List.mem_map.mp h
  have := key 0 _ hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨k, ?_, this.1, this.2⟩
  rw [Int64.toInt_ofNat']
  have := this.1
  simp only at this
  exact Int.bmod_eq_of_le (by rw [show Int64.size = 2 ^ 64 from rfl]; omega) (by rw [show Int64.size = 2 ^ 64 from rfl]; omega)

theorem ofNat_toInt {n : Nat} (h : n < 2 ^ 31) : (Int32.ofNat n).toInt = n := by
  rw [Int32.toInt_ofNat']
  exact Int.bmod_eq_of_le (by rw [show Int32.size = 2 ^ 32 from rfl]; omega) (by rw [show Int32.size = 2 ^ 32 from rfl]; omega)

theorem decode_small (b : Array UInt8) (i : Nat) (h : (b.getD i 0).toNat < 128) :
    (GoString.decodeAt b i).1.toInt = (b.getD i 0).toNat := by
  unfold GoString.decodeAt
  simp only [Nat.add_zero, h, ite_true]
  exact ofNat_toInt (by omega)

theorem decode_large (b : Array UInt8) (i : Nat) (h : 128 ≤ (b.getD i 0).toNat) :
    128 ≤ (GoString.decodeAt b i).1.toInt := by
  have ofNat : ∀ n : Nat, 128 ≤ n → n < 2 ^ 31 → 128 ≤ (Int32.ofNat n).toInt := by
    intro n h1 h2; rw [ofNat_toInt h2]; omega
  have bad : 128 ≤ (0xFFFD : Int32).toInt := by decide
  have sel : ∀ (p : Bool) (n w : Nat), (p = true → 128 ≤ n ∧ n < 2 ^ 31) →
      128 ≤ (if p = true then (Int32.ofNat n, w) else ((0xFFFD : Int32), 1)).1.toInt := by
    intro p n w hp
    cases p
    · exact bad
    · exact ofNat n (hp rfl).1 (hp rfl).2
  have hlt := (b.getD i 0).toNat_lt
  unfold GoString.decodeAt
  simp only [Nat.add_zero]
  by_cases h1 : (b.getD i 0).toNat < 194
  · rw [ite_eq_right (by omega), ite_eq_left h1]; exact bad
  rw [ite_eq_right (by omega), ite_eq_right h1]
  by_cases h2 : (b.getD i 0).toNat < 224
  · rw [ite_eq_left h2]; split
    · exact ofNat _ (by omega) (by omega)
    · exact bad
  rw [ite_eq_right h2]
  by_cases h3 : (b.getD i 0).toNat < 240
  · rw [ite_eq_left h3]
    apply sel
    intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨_, hlo⟩, hhi⟩, _⟩ := hc
    have hhi := Nat.le_trans hhi (show _ ≤ 191 by split <;> omega)
    by_cases hq : (b.getD i 0).toNat = 224
    · rw [ite_eq_left hq] at hlo; omega
    · rw [ite_eq_right hq] at hlo; omega
  rw [ite_eq_right h3]
  by_cases h4 : (b.getD i 0).toNat < 245
  · rw [ite_eq_left h4]
    apply sel
    intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨_, hlo⟩, hhi⟩, _⟩, _⟩ := hc
    have hhi := Nat.le_trans hhi (show _ ≤ 191 by split <;> omega)
    by_cases hq : (b.getD i 0).toNat = 240
    · rw [ite_eq_left hq] at hlo; omega
    · rw [ite_eq_right hq] at hlo; omega
  rw [ite_eq_right h4]; exact bad

/-- A rune below 128 is the byte. -/
theorem rune_byte (s : GoString) {r : Int64} {c : Int32} (h : (r, c) ∈ s.runes) :
    ∃ k : Nat, r.toInt = k ∧ k < s.data.size ∧ (c.toInt < 128 → c.toInt = (s.data[k]!).toNat) ∧
      ((s.data[k]!).toNat < 128 → c.toInt = (s.data[k]!).toNat) := by
  obtain ⟨k, h1, h2, rfl⟩ := mem_runes h
  have e : s.data[k]! = s.data.getD k 0 := by simp [Array.getD, h2]
  refine ⟨k, h1, h2, ?_, ?_⟩ <;> rw [e]
  case refine_2 => exact decode_small _ _
  intro hc
  apply decode_small
  apply Decidable.byContradiction
  intro hn
  have := decode_large s.data k (by omega)
  omega

/-! ## The functions of the parser -/

theorem isSpace_eq (r : Int32) : isSpace r = pure (decide ((r = 9) ∨ (r = 11) ∨ (r = 12) ∨ (r = 13) ∨ (r = 32) ∨ (r = 133) ∨ (r = 160))) := by
  unfold isSpace; split <;> simp_all

theorem isLineEnd_eq (r : Int32) : isLineEnd r = pure (decide ((r = 10) ∨ (r = 13))) := by
  unfold isLineEnd; split <;> simp_all

theorem isSpace_returns (r : Int32) : (isSpace r).Returns := ⟨_, isSpace_eq r⟩

theorem isLineEnd_returns (r : Int32) : (isLineEnd r).Returns := ⟨_, isLineEnd_eq r⟩

theorem uSpace_returns (r : Int32) : (Go2Lean.Unicode.IsSpace r).Returns := by
  obtain ⟨v, h, _⟩ := GoM.ok_of_triple (Go2Lean.Unicode.IsSpace.correct r) trivial
  exact ⟨v, h⟩

/-- A text without the characters `$` and `\`. -/
def Calm (l : List UInt8) : Prop := ∀ x ∈ l, x.toNat ≠ 36 ∧ x.toNat ≠ 92

/-- The error postcondition for the text `l`: the value is too long, and `l` has a `$` or a `\`. -/
def Stop (l : List UInt8) (e : GoError) : Prop := TooLong e ∧ ¬ Calm l

theorem Calm.sub {l l' : List UInt8} (h : Calm l) (hs : ∀ x ∈ l', x ∈ l) : Calm l' := fun x hx => h x (hs x hx)

/-- A part of a slice has no other bytes. -/
theorem part_sub {s r : Slice UInt8} {n : Int} {o : Nat} (h : (r.data.size : Int) = n ∧
    ∀ k : Nat, k < r.data.size → r.data[k]! = s.data[o + k]!) (hn : n + o ≤ s.data.size) :
    ∀ x ∈ r.data.toList, x ∈ s.data.toList := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [Array.length_toList] at hk
  have e := h.2 k hk
  have hk' : o + k < s.data.size := by omega
  simp only [getElem!_def, Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem hk'] at e
  rw [Array.getElem_toList, e]
  exact Array.getElem_mem_toList hk'

theorem indexOfNonSpaceChar_spec (src : Slice UInt8) :
    ⦃ True ⦄ indexOfNonSpaceChar src ⦃ fun r => -1 ≤ r.toInt ∧ r.toInt < (src.size : Int) ⦄ := by
  vcgen [indexOfNonSpaceChar]
  case vc1 r =>
    obtain ⟨v, h⟩ := uSpace_returns r
    exact ⟨!v, by rw [h]; rfl⟩
  all_goals (simp_all; done)

theorem eq_neg_one (x : Int64) : x = -1 ↔ x.toInt = -1 :=
  ⟨fun h => by rw [h]; rfl, fun h => Int64.toInt_inj.mp h⟩

/-- `r` is not longer than `s`, and has only bytes of `s`. -/
def Within (r s : Slice UInt8) : Prop := r.data.size ≤ s.data.size ∧ ∀ x ∈ r.data.toList, x ∈ s.data.toList

theorem Within.trans {a b c : Slice UInt8} (h : Within a b) (h' : Within b c) : Within a c :=
  ⟨Nat.le_trans h.1 h'.1, fun x hx => h'.2 x (h.2 x hx)⟩

theorem Within.empty (s : Slice UInt8) : Within default s := ⟨Nat.zero_le _, fun x hx => by cases hx⟩

theorem Within.part {s r : Slice UInt8} {lo : Int64} (h : (r.data.size : Int) = s.data.size - lo.toInt ∧
    ∀ k : Nat, k < r.data.size → r.data[k]! = s.data[lo.toInt.toNat + k]!) (h0 : 0 ≤ lo.toInt)
    (h1 : lo.toInt ≤ s.data.size) : Within r s :=
  ⟨by omega, part_sub h (by omega)⟩

theorem Within.two {s a b r : Slice UInt8} {lo hi : Int64} (w : Within r b)
    (h2 : (b.data.size : Int) = a.data.size - hi.toInt ∧
      ∀ k : Nat, k < b.data.size → b.data[k]! = a.data[hi.toInt.toNat + k]!)
    (h1 : (a.data.size : Int) = s.data.size - lo.toInt ∧
      ∀ k : Nat, k < a.data.size → a.data[k]! = s.data[lo.toInt.toNat + k]!)
    (b2 : 0 ≤ hi.toInt ∧ hi.toInt ≤ a.data.size) (b1 : 0 ≤ lo.toInt ∧ lo.toInt ≤ s.data.size) : Within r s :=
  w.trans ((Within.part h2 b2.1 b2.2).trans (Within.part h1 b1.1 b1.2))

theorem Within.calm {a b : Slice UInt8} (h : Within a b) (hc : Calm b.data.toList) : Calm a.data.toList :=
  hc.sub h.2

/-- A statement starts with a byte that is not white space, or there is none. -/
theorem getStatementStart_spec (bound : Nat) : ∀ src : Slice UInt8, getStatementStart.measure src < bound →
    ⦃ True ⦄ getStatementStart src
    ⦃ fun r => Within r src ⦄ := by
  induction bound with
  | zero => intros; omega
  | succ bound ih =>
    intro src below
    rw [getStatementStart]
    try dsimp only
    vcgen [ih, indexOfNonSpaceChar_spec, isCharFunc]
    all_goals simp only [Slice.toInt_len, Slice.size, Go2Lean.natCast_eq_cast, Int.toNat_natCast,
      show Int64.toInt 0 = 0 from rfl, show (0 : Int).toNat = 0 from rfl, eq_neg_one] at *
    case vc8 => exact ⟨_, rfl⟩
    case vc1 | vc9 => exact Within.empty _
    case vc7 => exact Within.part ‹_› (by omega) (by omega)
    case vc2 | vc3 | vc4 | vc5 | vc6 => omega
    all_goals
      rename (_ ∧ _) ∧ _ ∧ _ => hp
      rename ¬ ¬ _ = _ => h35
      have ⟨c, hm, hc, _⟩ := hp.2.2 (by omega)
      obtain ⟨k, h1, h2, h3, h4⟩ := rune_byte _ hm
      have hc : c = 10 := of_decide_eq_true hc
      have h3 := h3 (by rw [hc]; decide)
      have hk : k ≠ 0 := by
        rintro rfl
        have e : (GoString.ofSlice _).data[0]! = 35 := Decidable.not_not.mp h35
        rw [e, hc] at h3; exact absurd h3 (by decide)
      first
        | omega
        | exact Within.two ‹Within _ _› ‹_› ‹_› (by omega) (by omega)

/-! ## A match of a pattern that must consume a rune is not empty -/

section matcher
open Re

/-- Each match of the pattern consumes a rune. -/
def eats : Re → Bool
  | .char _ | .foldChar _ | .foldCls _ | .any | .cls _ => true
  | .cat a b => eats a || eats b
  | .alt a b => eats a && eats b
  | .group _ x | .plus _ x | .plusIter _ x => eats x
  | _ => false

theorem runeAt_width (src : Array UInt8) (i : Nat) (h : i < src.size) : 1 ≤ (runeAt src i).2 := by
  have := GoString.decodeAt_width src i h
  unfold runeAt
  exact this.1

variable {G : Option (Nat × Caps) → Prop}

theorem first_ind {a : Option (Nat × Caps)} {b : Unit → Option (Nat × Caps)}
    (ha : G a) (hb : G (b ())) : G (first a b) := by
  cases a <;> assumption

/-- The matcher calls the continuation only at places from `i` on. -/
theorem run_any (src : Array UInt8) (hn : G none) (s fuel : Nat) (r : Re) (i : Nat) (c : Caps)
    (k : Nat → Caps → Option (Nat × Caps)) (hi : s ≤ i) (hc : 1 < c.size)
    (hk : ∀ j, s ≤ j → ∀ d, 1 < d.size → G (k j d)) : G (run src fuel r i c k) := by
  induction fuel generalizing r i c k with
  | zero => exact hn
  | succ fuel ih =>
    cases r <;> rw [run] <;> try dsimp only
    all_goals
      repeat' first
        | exact hn
        | exact hk _ (by omega) _ (by simp [Array.set!, *])
        | apply first_ind
        | exact ih _ _ _ _ (by omega) (by simp [*]) hk
        | apply ih _ _ _ _ (by omega) (by simp [Array.set!, *]); intro j hj d hd; try dsimp only
        | split

theorem run_eats (src : Array UInt8) (hn : G none) (s fuel : Nat) (r : Re) (i : Nat) (c : Caps)
    (k : Nat → Caps → Option (Nat × Caps)) (hr : eats r = true) (hi : s ≤ i) (hc : 1 < c.size)
    (hk : s < src.size → ∀ j, s + 1 ≤ j → ∀ d, 1 < d.size → G (k j d)) :
    G (run src fuel r i c k) := by
  induction fuel generalizing r i c k with
  | zero => exact hn
  | succ fuel ih =>
    cases r <;> simp only [eats, Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true] at hr <;>
      rw [run] <;> try dsimp only
    case char | foldChar | foldCls | any | cls =>
      split
      · rename_i h
        have := runeAt_width src i h
        split
        · exact hk (by omega) _ (by omega) _ hc
        · exact hn
      · exact hn
    case cat a b =>
      by_cases ha : eats a = true
      · exact ih _ _ _ _ ha hi hc fun hs j hj d hd =>
          run_any src hn (s + 1) _ _ _ _ _ hj hd (hk hs)
      · exact run_any src hn s _ _ _ _ _ hi hc fun j hj d hd =>
          ih _ _ _ _ (hr.resolve_left ha) hj hd hk
    case alt => exact first_ind (ih _ _ _ _ hr.1 hi hc hk) (ih _ _ _ _ hr.2 hi hc hk)
    case group =>
      exact ih _ _ _ _ hr hi (by simp [Array.set!, hc]) fun hs j hj d hd =>
        hk hs _ hj _ (by simp [Array.set!, hd])
    case plus | plusIter =>
      apply ih _ _ _ _ hr hi hc
      intro hs j hj d hd
      try dsimp only
      repeat' first
        | exact hn
        | exact hk hs _ hj _ hd
        | apply first_ind
        | exact run_any src hn (s + 1) _ _ _ _ _ hj hd (hk hs)
        | split

theorem search_nonempty (r : Regexp) (s : GoString) (c : Caps) (hr : eats r.prog = true)
    (hl : r.longest = false) (h : search r s.data 0 = some c) :
    ∃ a b, span c 0 = some (a, b) ∧ a < b ∧ a < s.data.size := by
  have key : ∀ fuel n i, search.go r s.data fuel (Array.replicate (2 * (r.ncap + 1)) none) n i = some c →
      ∃ a b, span c 0 = some (a, b) ∧ a < b ∧ a < s.data.size := by
    intro fuel n
    induction n with
    | zero => intro i h; simp [search.go] at h
    | succ n ih =>
      intro i h
      rw [search.go] at h
      split at h
      · cases h
      split at h
      · rename_i e d he
        have := run_eats (G := fun v => ∀ p, v = some p → i + 1 ≤ p.1 ∧ 1 < p.2.size ∧ i < s.data.size)
          s.data (by simp) i fuel r.prog i _ (fun e c => some (e, c)) hr (Nat.le_refl _)
          (by simp; omega) (by intro hs j hj d hd p hp; cases hp; exact ⟨hj, hd, hs⟩) _ he
        obtain ⟨h1, h2, h3⟩ := this
        have h2 : 1 < d.size := h2
        have h0 : 0 < d.size := by omega
        cases h
        exact ⟨i, e, by simp [span, Array.set!, h2, h0], h1, h3⟩
      · split at h
        · exact ih _ h
        · cases h
  unfold search at h
  rw [hl] at h
  simp only [Bool.false_eq_true, ite_false] at h
  exact key _ _ _ h

/-- Each match of the pattern reads the ASCII character `x`. -/
def needs (x : Nat) : Re → Bool
  | .char c => c == x
  | .cat a b => needs x a || needs x b
  | .alt a b => needs x a && needs x b
  | .group _ r | .plus _ r | .plusIter _ r => needs x r
  | _ => false

theorem runeAt_ne {x : Nat} (hx : x < 128) (src : Array UInt8) (i : Nat) (hi : i < src.size)
    (h : ∀ b ∈ src.toList, b.toNat ≠ x) : (runeAt src i).1 ≠ x := by
  have hb := h src[i] (by simp)
  have e : (src.getD i 0) = src[i] := by simp [Array.getD, hi]
  show (GoString.decodeAt src i).1.toInt.toNat ≠ x
  by_cases hs : (src.getD i 0).toNat < 128
  · rw [decode_small src i hs, e]; omega
  · have := decode_large src i (by omega); omega

theorem run_needs {x : Nat} (hx : x < 128) (src : Array UInt8) (h : ∀ b ∈ src.toList, b.toNat ≠ x) (fuel : Nat) (r : Re)
    (i : Nat) (c : Caps) (k : Nat → Caps → Option (Nat × Caps)) (hc : 1 < c.size) (hr : needs x r = true) :
    run src fuel r i c k = none := by
  induction fuel generalizing r i c k with
  | zero => rfl
  | succ fuel ih =>
    cases r <;> simp only [needs, Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true, beq_iff_eq] at hr <;>
      rw [run] <;> try dsimp only
    case char =>
      split
      · rename_i hi
        have := runeAt_ne hx src i hi h
        rw [ite_eq_right (by rw [hr]; simpa using this)]
      · rfl
    case cat a b =>
      by_cases ha : needs x a = true
      · exact ih _ _ _ _ hc ha
      · exact run_any (G := (· = none)) src rfl i _ _ _ _ _ (Nat.le_refl _) hc fun j _ d hd =>
          ih _ _ _ _ hd (hr.resolve_left ha)
    case alt => rw [ih _ _ _ _ hc hr.1]; exact ih _ _ _ _ hc hr.2
    case group => exact ih _ _ _ _ (by simp [Array.set!, hc]) hr
    case plus | plusIter => exact ih _ _ _ _ hc hr

/-- In a text without the character `x`, a pattern that needs it has no match. -/
theorem search_needs {x : Nat} (hx : x < 128) (r : Regexp) (src : Array UInt8) (hr : needs x r.prog = true)
    (hl : r.longest = false) (h : ∀ b ∈ src.toList, b.toNat ≠ x) (s : Nat) : search r src s = none := by
  have key : ∀ fuel n i, search.go r src fuel (Array.replicate (2 * (r.ncap + 1)) none) n i = none := by
    intro fuel n
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      rw [search.go, run_needs hx src h _ _ _ _ _ (by simp; omega) hr]
      split
      · rfl
      · split
        · rename_i he; cases he
        · split
          · exact ih _
          · rfl
  unfold search
  rw [hl]
  exact key _ _ _

theorem checked_self (s : GoString) : Std.checkedReplacement s.data.toList = pure s := by
  have hz := s.size_lt
  unfold Std.checkedReplacement
  split
  · rw [GoString.ofBytes_self]
  · rename_i hn; exact absurd (by simpa using hz) hn

theorem replaceFunc_needs {x : Nat} (hx : x < 128) (r : Regexp) (src : GoString) (f : GoString → GoM GoString)
    (hr : needs x r.prog = true) (hl : r.longest = false) (h : ∀ b ∈ src.data.toList, b.toNat ≠ x) :
    Std.regexpReplaceAllStringFunc (some r) src f = pure src := by
  have h1 : Re.replaceAllM r src.data (Re.replacementBytes src.data f) (src.data.size + 3) 0 0 =
      pure src.data.toList := by
    rw [Re.replaceAllM, search_needs hx r src.data hr hl h]
    simp
  simp only [Std.regexpReplaceAllStringFunc, Std.reOrPanic, pure_bind, h1]
  exact checked_self src

theorem replace_needs {x : Nat} (hx : x < 128) (r : Regexp) (src repl : GoString)
    (hr : needs x r.prog = true) (hl : r.longest = false) (h : ∀ b ∈ src.data.toList, b.toNat ≠ x) :
    Std.regexpReplaceAllString (some r) src repl = pure src := by
  have h1 : Std.expandedBytes r src.data repl.data = src.data.toList := by
    unfold Std.expandedBytes Re.replaceAll
    rw [Re.replaceAll.go, search_needs hx r src.data hr hl h]
    simp
  simp only [Std.regexpReplaceAllString, Std.reOrPanic, pure_bind]
  show Std.checkedReplacement (Std.expandedBytes r src.data repl.data) = _
  rw [h1]
  exact checked_self src

end matcher

/-! ## The expansion of a value -/

theorem groups : Go2Lean.Std.numSubexp expandVarRegex = 4 := by decide +kernel

theorem returns_of {α : Type} {x : GoM α} {Q : α → Prop} (h : ⦃ True ⦄ x ⦃ Q ⦄) : x.Returns := by
  obtain ⟨v, hv, _⟩ := GoM.ok_of_triple h trivial
  exact ⟨v, hv⟩

theorem expandVar_eats (r : Regexp) (h : expandVarRegex = some r) :
    eats r.prog = true ∧ r.longest = false := by
  have : (match expandVarRegex with | some r => eats r.prog && !r.longest | none => false) = true := by
    decide +kernel
  rw [h] at this
  simpa using this

/-- The whole match of `expandVarRegex` has a byte: the pattern has a `$`. -/
theorem match_nonempty (s : GoString) (xs : Slice GoString)
    (h : ∀ r : Regexp, expandVarRegex = some r →
      xs.data.toList = ((Re.search r s.data 0).map (Std.submatches r s)).getD [])
    (hx : xs.data.size ≠ 0) : 1 ≤ (xs.data[0]!).data.size := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp expandVarRegex.ne_nil
  have h := h r hr
  have ⟨h1, h2⟩ := expandVar_eats r hr
  cases hc : Re.search r s.data 0 with
  | none =>
    rw [hc] at h
    exact absurd (by rw [← Array.length_toList, h]; rfl) hx
  | some c =>
    obtain ⟨a, b, hs, hab, ha⟩ := search_nonempty r s c h1 h2 hc
    rw [hc] at h
    have e : xs.data[0]! = Re.sub s.data a b := by
      have h' : xs.data.toList[0]! = Re.sub s.data a b := by
        rw [h]
        simp [Std.submatches, List.range_succ_eq_map, hs]
      rw [← h']; simp [getElem!_def]
    have hz := s.size_lt
    rw [e, Re.sub, ← Array.length_toList, GoString.ofBytes_data]
    · simp; omega
    · simp; omega

theorem expandVariables_spec (v : GoString) (m : GoMap GoString GoString) :
    ⦃ True ⦄ expandVariables v m ⦃ fun _ => True; TooLong ⦄ := by
  apply triple_or
  intro _
  unfold expandVariables
  simp only []
  apply replaceFunc_or _ _ _ expandVarRegex.ne_nil
  intro s
  apply returns_of (Q := fun _ => True)
  vcgen
  case vc1 => exact expandVarRegex.ne_nil
  all_goals
    rename (_ ∨ _) ∧ _ => hx
    rename ¬ (_ == 0) = true => h0
    have h0 := fun h => h0 (beq_iff_eq.mpr h)
    have hsz := hx.1.resolve_left h0
    have hm := match_nonempty s _ hx.2 h0
    rw [groups] at hsz
    simp only [show Int64.toInt 0 = 0 from rfl, show Int64.toInt 1 = 1 from rfl,
      show Int64.toInt 2 = 2 from rfl, show Int64.toInt 4 = 4 from rfl,
      show (0 : Int).toNat = 0 from rfl, GoString.toInt_len, GoString.size, Go2Lean.natCast_eq_cast] at *
    first | omega | skip

theorem bind_or {α β : Type} {x : GoM α} {k : α → GoM β}
    (hx : (∃ v, x = pure v ∧ True) ∨ x = throw tooLong)
    (hk : ∀ v, (∃ w, k v = pure w ∧ True) ∨ k v = throw tooLong) :
    (∃ w, x >>= k = pure w ∧ True) ∨ x >>= k = throw tooLong := by
  rcases hx with ⟨v, rfl, _⟩ | rfl
  · exact hk v
  · exact .inr rfl

theorem expandEscapes_spec (str : GoString) :
    ⦃ True ⦄ expandEscapes str ⦃ fun _ => True; TooLong ⦄ := by
  apply triple_or
  intro _
  unfold expandEscapes
  apply bind_or
  · apply replaceFunc_or _ _ _ escapeRegex.ne_nil
    intro s
    apply returns_of (Q := fun _ => True)
    vcgen
  · intro out
    exact replace_or _ _ _ unescapeCharsRegex.ne_nil

/-- A value without a `$` is not changed. -/
theorem expandVariables_id (v : GoString) (m : GoMap GoString GoString)
    (h : ∀ x ∈ v.data.toList, x.toNat ≠ 36) : expandVariables v m = pure v := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp expandVarRegex.ne_nil
  have : (match expandVarRegex with | some r => needs 36 r.prog && !r.longest | none => false) = true := by
    decide +kernel
  rw [hr] at this
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  unfold expandVariables
  rw [hr, replaceFunc_needs (by decide) r v _ this.1 this.2 h]

/-- A value without a backslash is not changed. -/
theorem expandEscapes_id (v : GoString) (h : ∀ x ∈ v.data.toList, x.toNat ≠ 92) : expandEscapes v = pure v := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp escapeRegex.ne_nil
  obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.mp unescapeCharsRegex.ne_nil
  have h1 : (match escapeRegex with | some r => needs 92 r.prog && !r.longest | none => false) = true := by
    decide +kernel
  have h2 : (match unescapeCharsRegex with | some r => needs 92 r.prog && !r.longest | none => false) = true := by
    decide +kernel
  rw [hr] at h1
  rw [hr'] at h2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
  unfold expandEscapes
  rw [hr, hr', replaceFunc_needs (by decide) r v _ h1.1 h1.2 h]
  show Std.regexpReplaceAllString (some r') v _ = _
  rw [replace_needs (by decide) r' v _ h2.1 h2.2 h]

theorem triple_calm {α : Type} {x : GoM α} {l : List UInt8} {v : α} (h : ⦃ True ⦄ x ⦃ fun _ => True; TooLong ⦄)
    (hc : Calm l → x = pure v) : ⦃ True ⦄ x ⦃ fun r => Calm l → r = v; Stop l ⦄ := by
  by_cases hl : Calm l
  · rw [hc hl]; vcgen
  · have := h.le_wp trivial
    cases x with
    | ok a => exact ⟨fun _ => fun h => absurd h hl⟩
    | error e => exact ⟨fun _ => ⟨this, hl⟩⟩

theorem expandVariables_stop (v : GoString) (m : GoMap GoString GoString) :
    ⦃ True ⦄ expandVariables v m ⦃ fun r => Calm v.data.toList → r = v; Stop v.data.toList ⦄ :=
  triple_calm (expandVariables_spec v m) fun h => expandVariables_id v m fun x hx => (h x hx).1

theorem expandEscapes_stop (v : GoString) :
    ⦃ True ⦄ expandEscapes v ⦃ fun r => Calm v.data.toList → r = v; Stop v.data.toList ⦄ :=
  triple_calm (expandEscapes_spec v) fun h => expandEscapes_id v fun x hx => (h x hx).2

theorem i0 : Int64.toInt 0 = 0 := rfl
theorem i1 : Int64.toInt 1 = 1 := rfl
theorem n0 : (0 : Int).toNat = 0 := rfl

theorem inv_swap {β : Type} (l : Lean.Loop) (init : β) (f : Unit → β → GoM (ForInStep β))
    (I J : Bool → β → Prop) (m : β → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk J) m := rfl

/-- What `left` is when `locateKeyName` gives no error: it is shorter than the
input, or it does not start with the end of a line. -/
def Progress (n : Nat) (left : Slice UInt8) : Prop :=
  left.size < n ∨ (left.size ≤ n ∧ 0 < n ∧ (left.size ≠ 0 → left.data[0]! ≠ 10 ∧ left.data[0]! ≠ 13))

/-- What is left after `isSpace` does not start with a carriage return, and
starts with a byte of the input. -/
theorem trimSpace_weak (s : Slice UInt8) :
    ⦃ True ⦄ Std.bytesTrimLeftFunc s isSpace
    ⦃ fun r => r.size ≤ s.size ∧ (r.size ≠ 0 → r.data[0]! ≠ 13 ∧ ∃ k : Nat, k < s.size ∧ r.data[0]! = s.data[k]!) ⦄ := by
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, _, h1, k, h2, h3, _, h5⟩ := GoM.ok_of_triple (Std.bytesTrimLeftFunc_spec s isSpace) isSpace_returns
  refine ⟨r, hr, h1, fun h0 => ?_⟩
  have hl : r.data.toList = s.data.toList.drop k := h3
  have hs : r.data.size = s.data.size - k := by
    rw [← Array.length_toList, hl, List.length_drop, Array.length_toList]
  have h0 : r.data.size ≠ 0 := h0
  have hk : k < s.data.size := by omega
  have e : r.data[0]! = s.data[k]! := by
    have : r.data.toList[0]! = s.data.toList[k]! := by
      rw [hl]; simp [List.getElem!_eq_getElem?_getD]
    simpa [getElem!_def] using this
  refine ⟨?_, k, hk, e⟩
  obtain ⟨c, hm, hc⟩ := h5 hk
  obtain ⟨j, j1, j2, j3, j4⟩ := rune_byte _ hm
  have hz := s.size_lt
  have : (Int64.ofNat k).toInt = k := by
    rw [Int64.toInt_ofNat']
    exact Int.bmod_eq_of_le (by rw [show Int64.size = 2 ^ 64 from rfl]; omega) (by rw [show Int64.size = 2 ^ 64 from rfl]; omega)
  have hj : j = k := by omega
  subst hj
  intro h13
  have b13 : (GoString.ofSlice s).data[j]! = 13 := by rw [← h13, e]; rfl
  have c13 : c = 13 := Int32.toInt_inj.mp (by rw [j4 (by rw [b13]; decide), b13]; rfl)
  rw [c13] at hc
  exact absurd hc (by decide)

theorem hasPrefix_weak (s p : Slice UInt8) : ⦃ True ⦄ Std.bytesHasPrefix s p ⦃ fun _ => True ⦄ := by
  vcgen [Std.bytesHasPrefix_spec]

theorem trimPrefix_weak (s p : Slice UInt8) : ⦃ True ⦄ Std.bytesTrimPrefix s p ⦃ fun r => r.size ≤ s.size ⦄ := by
  vcgen [Std.bytesTrimPrefix_spec]
  rename _ ∧ _ => h
  exact h.2.2

theorem indexSpace_weak (s : Slice UInt8) : ⦃ True ⦄ Std.bytesIndexFunc s isSpace ⦃ fun _ => True ⦄ := by
  vcgen [Std.bytesIndexFunc_spec]
  exact isSpace_returns _

theorem trimKey_weak (s : GoString) :
    ⦃ True ⦄ Std.stringsTrimRightFunc s Go2Lean.Unicode.IsSpace ⦃ fun _ => True ⦄ := by
  vcgen [Std.stringsTrimRightFunc_spec]
  exact uSpace_returns _

theorem isLetter_newline : Go2Lean.Unicode.IsLetter 10 = pure false := by
  set_option maxRecDepth 20000 in rfl
theorem isNumber_newline : Go2Lean.Unicode.IsNumber 10 = pure false := by
  set_option maxRecDepth 20000 in rfl

theorem isLetter_spec (r : Int32) : ⦃ True ⦄ Go2Lean.Unicode.IsLetter r ⦃ fun b => r = 10 → b = false ⦄ := by
  by_cases h : r = 10
  · subst h; rw [isLetter_newline]; vcgen
  · apply Std.triple_of; intro _
    obtain ⟨v, hv, _⟩ := GoM.ok_of_triple (Go2Lean.Unicode.IsLetter.correct r) trivial
    exact ⟨v, hv, fun h' => absurd h' h⟩

theorem isNumber_spec (r : Int32) : ⦃ True ⦄ Go2Lean.Unicode.IsNumber r ⦃ fun b => r = 10 → b = false ⦄ := by
  by_cases h : r = 10
  · subst h; rw [isNumber_newline]; vcgen
  · apply Std.triple_of; intro _
    obtain ⟨v, hv, _⟩ := GoM.ok_of_triple (Go2Lean.Unicode.IsNumber.correct r) trivial
    exact ⟨v, hv, fun h' => absurd h' h⟩

/-- The loop over the key, in the trimmed input `s`: an early result is an
error; and if there is none, the key has ended at `offset`, or no byte before
`i` is the end of a line. -/
def KeyInv (s : Slice UInt8) (done : Bool)
    (q : GoString × Option (GoString × Slice UInt8 × Option Err) × Int64 × Int64) : Prop :=
  (0 ≤ q.2.2.2.toInt ∧ q.2.2.2.toInt ≤ s.data.size) ∧
  (0 ≤ q.2.2.1.toInt ∧ q.2.2.1.toInt ≤ s.data.size) ∧
  (∀ e, q.2.1 = some e → e.2.2 ≠ none) ∧
  (q.2.2.1.toInt = 0 → q.2.1 = none → ∀ j : Nat, j < q.2.2.2.toInt.toNat → s.data[j]! ≠ 10) ∧
  (done = true → q.2.2.1.toInt = 0 → q.2.1 = none → q.2.2.2.toInt = s.data.size) ∧
  (done = false → q.2.2.1.toInt = 0 ∧ q.2.1 = none)

theorem key_swap (s : Slice UInt8) (l : Lean.Loop)
    (init : GoString × Option (GoString × Slice UInt8 × Option Err) × Int64 × Int64)
    (f : Unit → _ → GoM (ForInStep _)) (I : Bool → _ → Prop) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I)
        (fun x => (Int64.toInt s.len - x.2.2.2.toInt).toNat) =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk (KeyInv s))
        (fun x => (Int64.toInt s.len - x.2.2.2.toInt).toNat) := rfl

theorem succ_toInt {i : Int64} {n : Int} (h0 : 0 ≤ i.toInt) (h : i.toInt < n) (hn : n < 2 ^ 63) :
    (i + 1).toInt = i.toInt + 1 := by
  rw [Int64.toInt_add, i1]
  exact Int.bmod_eq_of_le (by omega) (by omega)

section key
variable {s : Slice UInt8} {k k' : GoString} {r : Option (GoString × Slice UInt8 × Option Err)} {o i : Int64}

theorem lt_len {i : Int64} {s : Slice UInt8} (h : i < s.len) : i.toInt < s.data.size := by
  have := Int64.lt_iff_toInt_lt.mp h
  rwa [Slice.toInt_len] at this

theorem KeyInv.init : KeyInv s false (k, none, 0, 0) :=
  ⟨by simp [i0], by simp [i0], by simp, fun _ _ j hj => absurd hj (by simp [i0]),
    by simp, fun _ => ⟨rfl, rfl⟩⟩

theorem KeyInv.step (h : KeyInv s false (k, r, o, i)) (hi : i < s.len) (hb : s.data[i.toInt.toNat]! ≠ 10) :
    KeyInv s false (k, r, o, i + 1) := by
  obtain ⟨⟨a, b⟩, c, d, e, _, g⟩ := h
  have hi := lt_len hi
  have hz := s.size_lt
  simp only at *
  have e1 := succ_toInt a hi (by omega)
  refine ⟨⟨by simp only [e1]; omega, by simp only [e1]; omega⟩, c, d, fun h1 h2 j hj => ?_, by simp, fun _ => g trivial⟩
  simp only [e1] at hj
  by_cases hq : j = i.toInt.toNat
  · rw [hq]; exact hb
  · exact e h1 h2 j (by omega)

theorem KeyInv.found (h : KeyInv s false (k, r, o, i)) (hi : i < s.len) :
    KeyInv s true (k', r, i + 1, i + 1) := by
  obtain ⟨⟨a, b⟩, c, d, _, _, _⟩ := h
  have hi := lt_len hi
  have hz := s.size_lt
  simp only at *
  have e1 := succ_toInt a hi (by omega)
  have p : 0 ≤ (i + 1).toInt ∧ (i + 1).toInt ≤ s.data.size := by omega
  exact ⟨p, p, d, fun h => by simp only at h; omega, fun _ h => by simp only at h; omega, by simp⟩

theorem KeyInv.fail {e : GoString × Slice UInt8 × Option Err} (h : KeyInv s false (k, r, o, i)) (hi : i < s.len)
    (he : e.2.2 ≠ none) : KeyInv s true (k, some e, o, i + 1) := by
  obtain ⟨⟨a, b⟩, c, _, _, _, _⟩ := h
  have hi := lt_len hi
  have hz := s.size_lt
  simp only at *
  have e1 := succ_toInt a hi (by omega)
  exact ⟨by simp only; omega, c, by rintro _ ⟨⟩; exact he, by simp, by simp, by simp⟩

theorem KeyInv.stop (h : KeyInv s false (k, r, o, i)) (hi : ¬ i < s.len) : KeyInv s true (k, r, o, i) := by
  obtain ⟨⟨a, b⟩, c, d, e, _, _⟩ := h
  have : ¬ i.toInt < s.data.size := fun h => hi (Int64.lt_iff_toInt_lt.mpr (by rw [Slice.toInt_len]; exact h))
  simp only at *
  exact ⟨⟨a, b⟩, c, d, e, fun _ _ _ => by simp only; omega, by simp⟩

theorem KeyInv.left {n : Nat} {p q : Slice UInt8} (h : KeyInv s true (k, r, o, i)) (hr : r = none)
    (hs : s.data.size ≤ n) (h0 : ¬ s.len = 0)
    (hp : (p.data.size : Int) = Int64.toInt s.len - o.toInt ∧
      ∀ j : Nat, j < p.data.size → p.data[j]! = s.data[o.toInt.toNat + j]!)
    (hq : q.data.size ≤ p.data.size ∧ (¬ q.data.size = 0 → ¬ q.data[0]! = 13 ∧
      ∃ j : Nat, j < p.data.size ∧ q.data[0]! = p.data[j]!)) : Progress n q := by
  obtain ⟨⟨a, b⟩, ⟨c, c'⟩, _, e, f, _⟩ := h
  have h0 : s.data.size ≠ 0 := fun h => h0 (Int64.toInt_inj.mp (by rw [Slice.toInt_len]; show (s.data.size : Int) = 0; omega))
  have hl : Int64.toInt s.len = s.data.size := Slice.toInt_len s
  simp only at *
  rw [hl] at hp
  unfold Progress Slice.size
  by_cases ho : o.toInt = 0
  · refine .inr ⟨by omega, by omega, fun hz => ⟨?_, (hq.2 hz).1⟩⟩
    obtain ⟨j, hj, hv⟩ := (hq.2 hz).2
    rw [hv, hp.2 j hj]
    have := f trivial ho hr
    exact e ho hr _ (by omega)
  · exact .inl (by omega)

theorem KeyInv.bounds {b : Bool} (h : KeyInv s b (k, r, o, i)) :
    (0 ≤ i.toInt ∧ i.toInt ≤ s.data.size) ∧ (0 ≤ o.toInt ∧ o.toInt ≤ s.data.size) := ⟨h.1, h.2.1⟩

theorem KeyInv.err {b : Bool} {x : GoString} {l : Slice UInt8} {e : Option Err} (h : KeyInv s b (k, r, o, i))
    (hr : r = some (x, l, e)) (he : e = none) : False := h.2.2.1 _ hr he

theorem KeyInv.less {m : Nat} (h : (Int64.toInt s.len - i.toInt).toNat = m ∧ KeyInv s false (k, r, o, i))
    (hi : i < s.len) : (Int64.toInt s.len - (i + 1).toInt).toNat < m := by
  have := h.2.bounds
  have hz := s.size_lt
  have hl := lt_len hi
  rw [← h.1, succ_toInt this.1.1 hl (by omega), Slice.toInt_len, Slice.size]
  omega

theorem conv10 {b : UInt8} (h : b = 10) : (conv b : Int32) = 10 := by rw [h]; rfl

end key

theorem errorf_ne (f : GoString) (a : List FmtArg) : errorf f a ≠ none := by simp [errorf]

attribute [local irreducible] KeyInv Progress in
set_option maxHeartbeats 2000000 in
theorem locateKeyName_spec (src : Slice UInt8) :
    ⦃ True ⦄ locateKeyName src ⦃ fun r => r.2.2 = none → Progress src.size r.2.1 ⦄ := by
  unfold locateKeyName
  simp only []
  simp only [key_swap]
  vcgen [trimSpace_weak, hasPrefix_weak, trimPrefix_weak, indexSpace_weak, trimKey_weak, isLetter_spec,
    isNumber_spec, isSpace, -Std.bytesTrimLeftFunc_spec, -Std.bytesHasPrefix_spec, -Std.bytesTrimPrefix_spec,
    -Std.bytesIndexFunc_spec, -Std.stringsTrimRightFunc_spec, -Go2Lean.Unicode.IsLetter.correct,
    -Go2Lean.Unicode.IsNumber.correct]
  all_goals try simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure,
    Lean.Order.CompleteLattice.ofProp_prop_eq] at *
  all_goals first
    | exact KeyInv.init
    | exact KeyInv.stop (And.right ‹_ ∧ KeyInv _ _ _›) ‹_›
    | exact KeyInv.found (And.right ‹_ ∧ KeyInv _ _ _›) ‹_›
    | exact KeyInv.fail (And.right ‹_ ∧ KeyInv _ _ _›) ‹_› (errorf_ne _ _)
    | exact KeyInv.left ‹_› ‹_› (by omega) ‹_› ‹_› ‹_›
    | exact KeyInv.less ‹_› ‹_›
    | exact (KeyInv.err ‹_› ‹_› ‹_›).elim
    | exact absurd ‹errorsNew _ = none› (by simp)
    | exact Int.le_refl _
    | exact (KeyInv.bounds ‹KeyInv _ _ _›).2.1
    | (have hb := KeyInv.bounds ‹KeyInv _ _ _›
       simp only [Slice.toInt_len, Slice.size, Go2Lean.natCast_eq_cast, i0] at *; omega)
    | (have hb := KeyInv.bounds (And.right ‹_ ∧ KeyInv _ _ _›)
       have hl := lt_len ‹_ < _›
       simp only [Slice.toInt_len, Slice.size, Go2Lean.natCast_eq_cast, i0] at *; omega)
    | (refine KeyInv.step (And.right ‹_ ∧ KeyInv _ _ _›) ‹_› (fun h => ?_)
       have hc := conv10 h
       first
         | (rw [hc] at *; revert ‹(10 : Int32) = 9 ∨ _›; decide)
         | (rw [h] at *; revert ‹(10 : UInt8) = 95›; decide)
         | (have h1 := ‹_ = 10 → _› hc; simp_all; done)
         | (simp_all; done))

/-! ### The bytes that are left are bytes of the input -/

theorem trimLeft_within (s : Slice UInt8) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ Std.bytesTrimLeftFunc s f ⦃ fun r => Within r s ⦄ := by
  apply Std.triple_of
  intro hf
  obtain ⟨r, hr, _, h1, k, _, h3, _⟩ := GoM.ok_of_triple (Std.bytesTrimLeftFunc_spec s f) hf
  exact ⟨r, hr, h1, fun x hx => List.mem_of_mem_drop ((show r.data.toList = s.data.toList.drop k from h3) ▸ hx)⟩

theorem trimSpace_within (s : Slice UInt8) :
    ⦃ True ⦄ Std.bytesTrimLeftFunc s isSpace ⦃ fun r => Within r s ⦄ :=
  Std.triple_of fun _ => GoM.ok_of_triple (trimLeft_within s isSpace) isSpace_returns

theorem trimPrefix_within (s p : Slice UInt8) : ⦃ True ⦄ Std.bytesTrimPrefix s p ⦃ fun r => Within r s ⦄ := by
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, _, h1, h2, h3⟩ := GoM.ok_of_triple (Std.bytesTrimPrefix_spec s p) trivial
  refine ⟨r, hr, h3, fun x hx => ?_⟩
  cases hp : Bytes.hasPrefix s p
  · rw [h2 hp] at hx; exact hx
  · rw [← (h1 hp).1]; exact List.mem_append_right _ hx

theorem Within.left {s t q r : Slice UInt8} {k : GoString} {b : Option (GoString × Slice UInt8 × Option Err)} {o i : Int64}
    (h : KeyInv s true (k, b, o, i)) (hs : Within s t)
    (hp : (q.data.size : Int) = Int64.toInt s.len - o.toInt ∧
      ∀ j : Nat, j < q.data.size → q.data[j]! = s.data[o.toInt.toNat + j]!) (hq : Within r q) : Within r t := by
  have hb := h.bounds.2
  rw [Slice.toInt_len] at hp
  exact hq.trans ((Within.part hp hb.1 hb.2).trans hs)

attribute [local irreducible] KeyInv Within in
set_option maxHeartbeats 2000000 in
theorem locateKeyName_within (src : Slice UInt8) :
    ⦃ True ⦄ locateKeyName src ⦃ fun r => r.2.2 = none → Within r.2.1 src ⦄ := by
  unfold locateKeyName
  simp only []
  simp only [key_swap]
  vcgen [trimSpace_within, hasPrefix_weak, trimPrefix_within, indexSpace_weak, trimKey_weak, isLetter_spec,
    isNumber_spec, isSpace, -Std.bytesTrimLeftFunc_spec, -Std.bytesHasPrefix_spec, -Std.bytesTrimPrefix_spec,
    -Std.bytesIndexFunc_spec, -Std.stringsTrimRightFunc_spec, -Go2Lean.Unicode.IsLetter.correct,
    -Go2Lean.Unicode.IsNumber.correct]
  all_goals try simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure,
    Lean.Order.CompleteLattice.ofProp_prop_eq] at *
  all_goals first
    | exact KeyInv.init
    | exact KeyInv.stop (And.right ‹_ ∧ KeyInv _ _ _›) ‹_›
    | exact KeyInv.found (And.right ‹_ ∧ KeyInv _ _ _›) ‹_›
    | exact KeyInv.fail (And.right ‹_ ∧ KeyInv _ _ _›) ‹_› (errorf_ne _ _)
    | exact Within.left ‹KeyInv _ _ _› ‹Within _ src› ‹_› ‹_›
    | exact Within.left ‹KeyInv _ _ _› (Within.trans ‹_› (Within.trans ‹Within _ _› ‹Within _ src›)) ‹_› ‹_›
    | exact KeyInv.less ‹_› ‹_›
    | exact (KeyInv.err ‹_› ‹_› ‹_›).elim
    | exact absurd ‹errorsNew _ = none› (by simp)
    | exact Int.le_refl _
    | exact (KeyInv.bounds ‹KeyInv _ _ _›).2.1
    | (have hb := KeyInv.bounds ‹KeyInv _ _ _›
       simp only [Slice.toInt_len, Slice.size, Go2Lean.natCast_eq_cast, i0] at *; omega)
    | (have hb := KeyInv.bounds (And.right ‹_ ∧ KeyInv _ _ _›)
       have hl := lt_len ‹_ < _›
       simp only [Slice.toInt_len, Slice.size, Go2Lean.natCast_eq_cast, i0] at *; omega)
    | (refine KeyInv.step (And.right ‹_ ∧ KeyInv _ _ _›) ‹_› (fun h => ?_)
       have hc := conv10 h
       first
         | (rw [hc] at *; revert ‹(10 : Int32) = 9 ∨ _›; decide)
         | (rw [h] at *; revert ‹(10 : UInt8) = 95›; decide)
         | (have h1 := ‹_ = 10 → _› hc; simp_all; done)
         | (simp_all; done))

/-! ## The value -/

/-- What `rest` is when `extractVarValue` gives no error. -/
def Shorter (src rest : Slice UInt8) : Prop :=
  (rest.size ≤ src.size ∧ (src.size ≠ 0 → src.data[0]! ≠ 10 ∧ src.data[0]! ≠ 13 → rest.size < src.size)) ∧ Within rest src

theorem lineEnd_weak (s : Slice UInt8) :
    ⦃ True ⦄ Std.bytesIndexFunc s isLineEnd
    ⦃ fun r => (-1 ≤ r.toInt ∧ r.toInt < (s.size : Int)) ∧
      (r.toInt = 0 → s.data[0]! = 10 ∨ s.data[0]! = 13) ⦄ := by
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, h1, _, h3⟩ := GoM.ok_of_triple (Std.bytesIndexFunc_spec s isLineEnd) isLineEnd_returns
  refine ⟨r, hr, h1, fun h0 => ?_⟩
  obtain ⟨c, hm, hc, _⟩ := h3 (by omega)
  obtain ⟨k, k1, k2, k3, _⟩ := rune_byte _ hm
  have hk : k = 0 := by omega
  subst hk
  rw [isLineEnd_eq] at hc
  have hc : c = 10 ∨ c = 13 := of_decide_eq_true hc
  have k3 : c.toInt < 128 → c.toInt = (s.data[0]!).toNat := k3
  rcases hc with rfl | rfl
  · left; apply UInt8.toNat_inj.mp; have := k3 (by decide); exact (Int.ofNat_inj.mp this).symm
  · right; apply UInt8.toNat_inj.mp; have := k3 (by decide); exact (Int.ofNat_inj.mp this).symm

/-- The loop back over the line `s`, to a comment. -/
def BackInv (s : Slice Int32) (q : Int64 × Int64) : Prop :=
  (0 ≤ q.1.toInt ∧ q.1.toInt ≤ s.data.size) ∧ (-1 ≤ q.2.toInt ∧ q.2.toInt < s.data.size)

theorem back_swap (s : Slice Int32) (l : Lean.Loop) (f : Unit → _ → GoM (ForInStep _)) (I : Bool → _ → Prop)
    (m : _ → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l (s.len, s.len - 1) f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l (s.len, s.len - 1) f (WhileInvariant.mk fun _ => BackInv s) m := rfl

/-- The loop to the quote that ends the value. -/
def QuoteInv (src : Slice UInt8) (q : GoString × Option (GoString × Slice UInt8 × Option Err) × Int64) : Prop :=
  1 ≤ q.2.2.toInt ∧ ∀ e, q.2.1 = some e → e.2.1.size < src.size ∧ Within e.2.1 src

theorem isSpace_weak (r : Int32) : ⦃ True ⦄ isSpace r ⦃ fun _ => True ⦄ :=
  Std.triple_of fun _ => ⟨_, isSpace_eq r, trivial⟩

theorem trimLine_weak (s : GoString) :
    ⦃ True ⦄ Std.stringsTrimFunc s isSpace ⦃ fun r => Calm s.data.toList → Calm r.data.toList ⦄ := by
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, _, a, b, h⟩ := GoM.ok_of_triple (Std.stringsTrimFunc_spec s isSpace) isSpace_returns
  refine ⟨r, hr, fun hc => hc.sub fun x hx => ?_⟩
  rw [h]
  exact List.mem_append_left _ (List.mem_append_right _ hx)

theorem trimQuote_right (s : Slice UInt8) (q : Int32) :
    ⦃ True ⦄ Std.bytesTrimRightFunc s (GoFunc.get (some fun v : Int32 => (pure (decide (v = q)) : GoM Bool)))
    ⦃ fun r => Within r s ⦄ := by
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, _, h1, k, _, h3, _⟩ := GoM.ok_of_triple (Std.bytesTrimRightFunc_spec s _) (fun c => ⟨_, rfl⟩)
  exact ⟨r, hr, h1, fun x hx => List.mem_of_mem_take ((show r.data.toList = s.data.toList.take k from h3) ▸ hx)⟩

theorem trimQuote_left (s : Slice UInt8) (q : Int32) :
    ⦃ True ⦄ Std.bytesTrimLeftFunc s (GoFunc.get (some fun v : Int32 => (pure (decide (v = q)) : GoM Bool)))
    ⦃ fun r => Within r s ⦄ :=
  Std.triple_of fun _ => GoM.ok_of_triple (trimLeft_within s _) (fun c => ⟨_, rfl⟩)

/-- An ASCII byte in the encoding of a rune is the rune. -/
theorem encode_byte (r : Int32) (x : UInt8) (hx : x ∈ GoString.encodeRune r) (h : x.toNat < 128) : r.toInt = x.toNat := by
  unfold GoString.encodeRune at hx
  have big : ∀ n : Nat, x = UInt8.ofNat n → 128 ≤ n → n < 256 → False := by
    rintro n rfl h1 h2
    rw [UInt8.toNat_ofNat'] at h
    omega
  split at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact absurd h (by decide)
  · rename_i hr
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hx, UInt8.toNat_ofNat']
      omega
    · split at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with e | e <;> exact (big _ e (by omega) (by omega)).elim
      · split at hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with e | e | e <;> exact (big _ e (by omega) (by omega)).elim
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with e | e | e | e <;> exact (big _ e (by omega) (by omega)).elim

/-- The runes of a part of a text without `$` and `\\` give a text without them. -/
theorem calm_line {s v : GoString} {p : Slice Int32} {o : Int64} (hc : Calm s.data.toList)
    (hp : (p.data.size : Int) = o.toInt - 0 ∧ ∀ k : Nat, k < p.data.size → p.data[k]! = (GoString.toRunes s).data[0 + k]!)
    (ho : o.toInt ≤ (GoString.toRunes s).data.size)
    (hv : v.data.toList = GoString.ofRunesBytes p ∧ v.data.size ≤ 4 * p.data.size) : Calm v.data.toList := by
  intro x hx
  rw [hv.1] at hx
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hl
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcm
  rw [Array.length_toList] at hk
  have e := hp.2 k hk
  have hk' : 0 + k < (GoString.toRunes s).data.size := by omega
  simp only [getElem!_def, Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem hk'] at e
  have hm : p.data[k] ∈ (GoString.toRunes s).data.toList := by rw [e]; exact Array.getElem_mem_toList hk'
  rw [(GoString.toRunes_spec s).1] at hm
  obtain ⟨⟨r, c⟩, hr, hrc⟩ := List.mem_map.mp hm
  obtain ⟨j, _, j2, j3, _⟩ := rune_byte s hr
  have hrc : c = p.data[k] := hrc
  rw [Array.getElem_toList, ← hrc] at hx
  by_cases hs : x.toNat < 128
  · have h1 := encode_byte c x hx hs
    have h2 := j3 (by omega)
    have := hc (s.data[j]!) (by simp only [getElem!_def, Array.getElem?_eq_getElem j2]; exact Array.getElem_mem_toList j2)
    omega
  · omega

theorem indexOf_weak (s : Slice UInt8) (q : Int32) :
    ⦃ True ⦄ Std.bytesIndexFunc s (GoFunc.get (some fun v : Int32 => (pure (decide (v = q)) : GoM Bool)))
    ⦃ fun r => -1 ≤ r.toInt ∧ r.toInt < (s.size : Int) ⦄ := by
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, h1, _⟩ := GoM.ok_of_triple (Std.bytesIndexFunc_spec s _) (fun c => ⟨_, rfl⟩)
  exact ⟨r, hr, h1⟩

theorem succ' {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 2 ^ 63 - 1) : (x + 1).toInt = x.toInt + 1 :=
  succ_toInt h0 (n := 2 ^ 63 - 1) h (by omega)

theorem pred' {x : Int64} (h0 : 0 ≤ x.toInt) : (x - 1).toInt = x.toInt - 1 := by
  have := x.toInt_lt
  rw [Int64.toInt_sub, i1]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem default_size : (default : Slice UInt8).data.size = 0 := rfl

/-- A line without runes has no bytes. -/
theorem runes_zero (d : Array UInt8) (hd : d.size < 2 ^ 63)
    (h : ((GoString.toRunes ⟨d, hd⟩).data.size : Int) = 0) : d.size = 0 := by
  by_cases hs : d.size = 0
  · exact hs
  · exfalso
    unfold GoString.toRunes GoString.runes at h
    unfold GoString.runesFrom at h
    simp only [dite_eq_left (show 0 < d.size by omega), List.map_cons, List.size_toArray, List.length_cons] at h
    omega

theorem im1 : (-1 : Int64).toInt = -1 := rfl

theorem back_init (s : Slice Int32) :
    (0 ≤ (s.data.size : Int) ∧ (s.data.size : Int) ≤ s.data.size) ∧
      -1 ≤ (s.len - 1).toInt ∧ (s.len - 1).toInt < s.data.size := by
  have h : s.len.toInt = s.data.size := s.toInt_len
  rw [pred' (by omega)]
  omega

theorem Stop.of {l l' : List UInt8} {e : GoError} (h : Stop l' e) (hc : Calm l → Calm l') : Stop l e :=
  ⟨h.1, fun h' => h.2 (hc h')⟩

theorem Within.head {s r : Slice UInt8} {n : Int} (h : (r.data.size : Int) = n - 0 ∧
    ∀ k : Nat, k < r.data.size → r.data[k]! = s.data[Int.toNat 0 + k]!) (hn : n ≤ s.data.size) : Within r s :=
  ⟨by omega, part_sub (n := n) ⟨by omega, h.2⟩ (by show n + ((0 : Nat) : Int) ≤ _; omega)⟩

theorem Within.tail {s r : Slice UInt8} {n : Int} (h : (r.data.size : Int) = s.data.size - n ∧
    ∀ k : Nat, k < r.data.size → r.data[k]! = s.data[n.toNat + k]!) (h0 : 0 ≤ n) (h1 : n ≤ s.data.size) : Within r s :=
  ⟨by omega, part_sub h (by omega)⟩

theorem Stop.line {src s : Slice UInt8} {v t : GoString} {p : Slice Int32} {o : Int64} {e : GoError}
    (h : Stop t.data.toList e) (ht : Calm v.data.toList → Calm t.data.toList)
    (hv : v.data.toList = GoString.ofRunesBytes p ∧ v.data.size ≤ 4 * p.data.size)
    (hp : (p.data.size : Int) = o.toInt - 0 ∧
      ∀ k : Nat, k < p.data.size → p.data[k]! = (GoString.toRunes (GoString.ofSlice s)).data[Int.toNat 0 + k]!)
    (ho : o.toInt ≤ (GoString.toRunes (GoString.ofSlice s)).data.size) (w : Within s src) : Stop src.data.toList e :=
  h.of fun hc => ht (calm_line (s := GoString.ofSlice s) (w.calm hc) hp ho hv)

theorem Stop.escaped {src a b c : Slice UInt8} {v : GoString} {e : GoError} (h : Stop v.data.toList e)
    (hv : Calm c.data.toList → v = GoString.ofSlice c) (h1 : Within c b) (h2 : Within b a) (w : Within a src) :
    Stop src.data.toList e :=
  h.of fun hc => by
    have c := (h1.trans (h2.trans w)).calm hc
    rw [hv c]
    exact c

theorem ofSlice_data (s : Slice UInt8) : (GoString.ofSlice s).data = s.data := rfl

theorem extractVarValue_spec (src : Slice UInt8) (vars : GoMap GoString GoString) :
    ⦃ src.size ≤ 2 ^ 60 ⦄ extractVarValue src vars
    ⦃ fun r => r.2.2 = none → Shorter src r.2.1; Stop src.data.toList ⦄ := by
  unfold extractVarValue
  simp only []
  simp only [back_swap, inv_swap (β := GoString × Option (GoString × Slice UInt8 × Option Err) × Int64) _ _ _ _
    (fun _ => QuoteInv src)]
  vcgen [lineEnd_weak, expandVariables_stop, expandEscapes_stop, trimQuote_left, trimQuote_right,
    -Std.bytesTrimLeftFunc_spec, -Std.bytesTrimRightFunc_spec, -Std.stringsTrimFunc_exact_spec, hasQuotePrefix, isCharFunc, isSpace_weak,
    trimLine_weak, indexOf_weak, -Std.bytesIndexFunc_spec, -Std.stringsTrimFunc_spec]
  all_goals try exact ⟨_, rfl⟩
  all_goals have hz := src.size_lt
  all_goals simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure,
    Lean.Order.CompleteLattice.ofProp_prop_eq, BackInv, QuoteInv, Shorter, Slice.toInt_len, Slice.size,
    Go2Lean.natCast_eq_cast, i0, i1, im1, eq_neg_one, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, ge_iff_le, gt_iff_lt,
    default_size, ofSlice_data, ← Int64.toInt_inj] at *
  all_goals try omega
  all_goals try (rw [succ' (by omega) (by omega)]; omega)
  all_goals try (rw [pred' (by omega)]; omega)
  all_goals try exact back_init _
  all_goals try exact ⟨⟨Nat.zero_le _, by omega⟩, Within.empty _⟩
  case vc59 hi _ _ _ he _ _ =>
    have := hi.2 _ he
    exact ⟨⟨Nat.le_of_lt this.1, fun _ _ => this.1⟩, this.2⟩
  case vc79 =>
    have w := Within.head (s := src) ‹(_ = _ - (0 : Int)) ∧ _› (by omega)
    exact (‹Stop _ _›).of (‹Within _ _›.trans (‹Within _ _›.trans w)).calm
  case vc80 =>
    have w := Within.head (s := src) ‹(_ = _ - (0 : Int)) ∧ _› (by omega)
    exact Stop.escaped ‹_› ‹_› ‹_› ‹_› w
  case vc103 => exact Stop.line ‹_› ‹_› ‹_› ‹_› (by omega) (Within.head ‹_› (by omega))
  case vc130 => exact Stop.line ‹_› ‹_› ‹_› ‹_› (by omega) (Within.head ‹_› (by omega))
  case vc97 | vc107 | vc134 => exact ⟨by omega, Within.tail ‹_› (by omega) (by omega)⟩
  case vc124 h1 _ h2 _ _ _ _ _ h3 h4 =>
    have := runes_zero _ _ h3
    refine ⟨⟨by omega, fun _ hc => ?_⟩, Within.tail h4 (by omega) (by omega)⟩
    have h0 : ¬ (src.data[0]! = 10 ∨ src.data[0]! = 13) := fun h => h.elim hc.1 hc.2
    have := mt h1.2 h0
    omega
  case vc58 => exact ⟨Int.le_refl _, by simp⟩
  case vc89 h _ => exact h.2
  case vc71 h _ => exact ⟨by rw [succ' (by omega) (by omega)]; omega, h.2.2⟩
  case vc75 h _ => exact ⟨by rw [succ' (by omega) (by omega)]; omega, h.2.2⟩
  case vc84 | vc88 =>
    refine ⟨by omega, ?_⟩
    rintro _ ⟨⟩
    rename_i hr
    have w := Within.tail hr (by rw [succ' (by omega) (by omega)]; omega) (by rw [succ' (by omega) (by omega)]; omega)
    rw [succ' (by omega) (by omega)] at hr
    exact ⟨by simp only []; omega, w⟩

/-! ## The parser -/

/-- One statement makes the input shorter. -/
theorem Progress.shorter {n : Nat} {left rest : Slice UInt8} (h : Progress n left) (h' : Shorter left rest) :
    rest.size < n := by
  obtain ⟨⟨h1, h2⟩, _⟩ := h'
  rcases h with h | ⟨h3, h4, h5⟩
  · omega
  · by_cases h0 : left.size = 0
    · omega
    · have := h2 h0 (h5 h0); omega

/-- The loop over the statements: the map is not nil, and each new key has cost
at least one byte of the input `src`. -/
def ParseInv (src : Slice UInt8) (n : Nat)
    (q : GoMap GoString GoString × Option (Option Err × GoMap GoString GoString) × Slice UInt8) : Prop :=
  q.1.live = true ∧ (∀ e, q.2.1 = some e → e.2.live = true) ∧ q.1.size + q.2.2.data.size ≤ n ∧
    q.2.2.data.size ≤ 2 ^ 60 ∧ (Calm src.data.toList → Calm q.2.2.data.toList)

theorem parse_swap (n : Nat) {β : Type} (l : Lean.Loop) (init : β) (f : Unit → β → GoIO (ForInStep β))
    (I J : Bool → β → World → Prop) (m : β → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk J) m := rfl

theorem mem_join {x : UInt8} {sep : List UInt8} {P : List (List UInt8)} (h : x ∈ sep.intercalate P) :
    x ∈ sep ∨ ∃ p ∈ P, x ∈ p := by
  induction P with
  | nil => simp [List.intercalate] at h
  | cons p P ih =>
    cases P with
    | nil => right; exact ⟨p, by simp, by simpa [List.intercalate] using h⟩
    | cons q P =>
      have e : sep.intercalate (p :: q :: P) = p ++ (sep ++ sep.intercalate (q :: P)) := by
        simp [List.intercalate, List.intersperse]
      rw [e] at h
      rcases List.mem_append.mp h with h | h
      · exact .inr ⟨p, by simp, h⟩
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · rcases ih h with h | ⟨p', hp, hx⟩
          · exact .inl h
          · exact .inr ⟨p', List.mem_cons_of_mem _ hp, hx⟩

theorem join_mem {x : UInt8} {sep p : List UInt8} {P : List (List UInt8)} (hp : p ∈ P) (hx : x ∈ p) :
    x ∈ sep.intercalate P := by
  induction P with
  | nil => cases hp
  | cons q P ih =>
    cases P with
    | nil =>
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa [List.intercalate] using hx
      · cases hp
    | cons q' P =>
      have e : sep.intercalate (q :: q' :: P) = q ++ (sep ++ sep.intercalate (q' :: P)) := by
        simp [List.intercalate, List.intersperse]
      rw [e]
      rcases List.mem_cons.mp hp with rfl | hp
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (List.mem_append_right _ (ih hp))

/-- The input with `\n` for each `\r\n`. -/
theorem crlf_weak (s : Slice UInt8) :
    ⦃ s.data.size ≤ 2 ^ 60 ⦄
    Std.bytesReplace s (GoString.toSlice (GoString.ofList [13, 10])) (GoString.toSlice (GoString.ofList [10])) (-1)
    ⦃ fun r => r.data.size ≤ s.data.size ∧ (Calm s.data.toList → Calm r.data.toList) ⦄ := by
  apply Std.triple_of
  intro hs
  obtain ⟨r, hr, he, _, _, hz⟩ := GoM.ok_of_triple (Std.bytesReplace_spec s (GoString.toSlice (GoString.ofList [13, 10]))
    (GoString.toSlice (GoString.ofList [10])) (-1)) (.inr (.inr (by decide)))
  refine ⟨r, hr, hz (by decide) (by decide), fun hc => ?_⟩
  obtain ⟨P, h1, h2, _⟩ := Strings.replace_parts (Bytes.str s)
    (Bytes.str (GoString.toSlice (GoString.ofList [13, 10]))) (Bytes.str (GoString.toSlice (GoString.ofList [10])))
    (Int64.toInt (-1)) (by decide) (by
      show (s.data.size + 1) * (1 + 1) < 2 ^ 63
      omega)
  have h1 : s.data.toList = List.intercalate [13, 10] P := h1
  have h2 : r.data.toList = List.intercalate [10] P := by rw [he]; exact h2
  intro x hx
  rw [h2] at hx
  rcases mem_join hx with h | ⟨p, hp, h⟩
  · rw [List.mem_singleton.mp h]; decide
  · exact hc x (h1 ▸ join_mem hp h)

theorem getStatementStart_weak (s : Slice UInt8) :
    ⦃ True ⦄ getStatementStart s ⦃ fun r => Within r s ⦄ :=
  getStatementStart_spec _ s (Nat.lt_succ_self _)

theorem locateKeyName_facts (src : Slice UInt8) :
    ⦃ True ⦄ locateKeyName src ⦃ fun r => r.2.2 = none → Progress src.size r.2.1 ∧ Within r.2.1 src ⦄ := by
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, h⟩ := GoM.ok_of_triple (locateKeyName_spec src) trivial
  obtain ⟨r', hr', h'⟩ := GoM.ok_of_triple (locateKeyName_within src) trivial
  have e := Except.ok.inj (hr.symm.trans hr')
  subst e
  exact ⟨r, hr, fun hn => ⟨h hn, h' hn⟩⟩

theorem insert_size {b : Bool} {x y : Nat} (h1 : b = true → x = y) (h2 : b = false → x = y + 1) : x ≤ y + 1 := by
  cases b
  · exact Nat.le_of_eq (h2 rfl)
  · exact Nat.le_succ_of_le (Nat.le_of_eq (h1 rfl))

theorem ofProp_world (p : Prop) (w : World) :
    (Lean.Order.CompleteLattice.ofProp p : World → Prop) w = p := by
  by_cases h : p
  · simp [h, Lean.Order.CompleteLattice.ofProp_true]
  · simp [h, Lean.Order.CompleteLattice.ofProp_false]

theorem meet_world (f g : World → Prop) (w : World) : Lean.Order.meet f g w = (f w ∧ g w) := by
  simp

theorem parseBytes_spec (src : Slice UInt8) (out : GoMap GoString GoString) :
    ⦃ fun _ => src.size ≤ 2 ^ 60 ∧ out.live = true ∧ out.size ≤ 2 ^ 60 ⦄ parseBytes src out
    ⦃ fun r _ => r.2.live = true; Stop src.data.toList ⦄ := by
  unfold parseBytes
  simp only []
  simp only [parse_swap (out.size + src.size) (β := GoMap GoString GoString × Option (Option Err × GoMap GoString GoString) × Slice UInt8)
    _ _ _ _ (fun _ q _ => ParseInv src (out.size + src.size) q)]
  vcgen [crlf_weak, getStatementStart_weak, locateKeyName_facts, extractVarValue_spec, -Std.bytesReplace_spec]
  all_goals try simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure,
    Lean.Order.CompleteLattice.ofProp_prop_eq, meet_world, ofProp_world, Slice.size, ParseInv, Int.toNat_natCast,
    Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at *
  case vc1 h => exact h.1
  case vc2 h _ hc => exact ⟨h.2.1, by simp, by omega, by omega, hc.2⟩
  case vc3 h _ _ e => exact h.2.1 _ e
  case vc4 h _ => exact h.1
  all_goals have h := ‹_ = _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _›
  all_goals obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  all_goals have w := ‹Within _ _›
  all_goals have hw := w.1
  case vc5 => exact ⟨h1, h2, by omega, by omega, fun hc => w.calm (h5 hc)⟩
  case vc6 => exact ⟨h1, by rintro _ ⟨⟩; exact h1, by omega, by omega, fun hc => w.calm (h5 hc)⟩
  all_goals have hk := ‹_ = none → Progress _ _ ∧ _› ‹_›
  case vc7 => rcases hk.1 with h | h <;> unfold Slice.size at h <;> omega
  case vc8 => exact (‹Stop _ _›).of fun hc => hk.2.calm (w.calm (h5 hc))
  case vc9 => exact ⟨h1, by rintro _ ⟨⟩; exact h1, by omega, by omega, fun hc => w.calm (h5 hc)⟩
  case vc10 => exact h1
  all_goals have hr := ‹_ = none → Shorter _ _› ‹_›
  all_goals have hs := hk.1.shorter hr
  all_goals unfold Slice.size at hs
  case vc11 => exact .inr (by omega)
  case vc12 => omega
  case vc13 =>
    have hm := ‹_ = true ∧ (∀ _, _) ∧ _›
    refine ⟨hm.1, h2, ?_, by omega, fun hc => (hr.2.trans hk.2).calm (w.calm (h5 hc))⟩
    have := insert_size hm.2.2.1 hm.2.2.2
    omega

theorem UnmarshalBytes_spec (src : Slice UInt8) :
    ⦃ fun _ => src.size ≤ 2 ^ 60 ⦄ UnmarshalBytes src ⦃ fun r _ => r.1.live = true; Stop src.data.toList ⦄ := by
  vcgen [UnmarshalBytes, parseBytes_spec]
  · rfl
  · exact Nat.zero_le _
  · assumption

theorem Unmarshal_spec (str : GoString) :
    ⦃ fun _ => str.size ≤ 2 ^ 60 ⦄ Unmarshal str ⦃ fun r _ => r.1.live = true; Stop str.data.toList ⦄ := by
  vcgen [Unmarshal, UnmarshalBytes_spec]
  · assumption
  · assumption

/-- **Headline 1.** `UnmarshalBytes` ends on every input of at most 2^60 bytes:
it returns, or it stops because the text of a value would have 2^63 bytes. It
stops only for an input with a `$` or a `\`, and it has no other panic (no
index or slice out of range, no nil map). -/
theorem UnmarshalBytes_returns (src : Slice UInt8) (h : src.size ≤ 2 ^ 60) (w : World) :
    (∃ m e, (UnmarshalBytes src).run' w = .ok (m, e) ∧ m.live = true) ∨
      ((UnmarshalBytes src).run' w = .error tooLong ∧ ∃ b ∈ src.data.toList, b = 36 ∨ b = 92) := by
  have h1 := (UnmarshalBytes_spec src).le_wp w h
  rw [StateT.wp_apply_eq] at h1
  have e : (UnmarshalBytes src).run' w = (fun p => p.1) <$> (UnmarshalBytes src).run w := rfl
  rw [e]
  cases hr : (UnmarshalBytes src).run w with
  | ok p => rw [hr] at h1; exact .inl ⟨p.1.1, p.1.2, rfl, h1⟩
  | error x =>
    rw [hr] at h1
    refine .inr ⟨by rw [show x = tooLong from h1.1]; rfl, ?_⟩
    apply Classical.byContradiction
    intro hn
    refine h1.2 fun b hb => ⟨fun h => hn ⟨b, hb, .inl (UInt8.toNat_inj.mp h)⟩, fun h => hn ⟨b, hb, .inr (UInt8.toNat_inj.mp h)⟩⟩

/-! ## Strings of ASCII bytes -/

theorem ofNat64 {n : Nat} (h : n < 2 ^ 63) : (Int64.ofNat n).toInt = n := by
  rw [Int64.toInt_ofNat']
  exact Int.bmod_eq_of_le (by rw [show Int64.size = 2 ^ 64 from rfl]; omega) (by rw [show Int64.size = 2 ^ 64 from rfl]; omega)

/-- The rune of an ASCII byte. -/
abbrev runeOf (b : UInt8) : Int32 := Int32.ofNat b.toNat

theorem conv_eq (b : UInt8) : (conv b : Int32) = runeOf b := by
  apply Int32.toInt_inj.mp
  have := b.toNat_lt
  rw [ofNat_toInt (by omega)]
  exact ofNat_toInt (n := b.toNat) (by omega)

theorem rune_at (s : GoString) {k : Nat} (hk : k < s.data.size) (h : (s.data[k]!).toNat < 128) :
    (Int64.ofNat k, runeOf s.data[k]!) ∈ s.runes := by
  have e : s.data[k]! = s.data[k] := by simp [hk]
  rw [e] at h ⊢
  exact List.mem_map.mpr ⟨_, GoString.mem_runesFrom_ascii s.data 0 k (Nat.zero_le _) hk h, rfl⟩

theorem last_rune (s : GoString) (h0 : 0 < s.data.size) (h : (s.data[s.data.size - 1]!).toNat < 128) :
    (Int64.ofNat (s.data.size - 1), runeOf s.data[s.data.size - 1]!) ∈ Strings.lastRunes s := by
  refine List.mem_map.mpr ⟨(s.data.size - 1, runeOf s.data[s.data.size - 1]!), ?_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, s.data.size = e + 1 := ⟨s.data.size - 1, by omega⟩
  have hg : s.data.getD e 0 = s.data[e]! := by simp [Array.getD, he]
  rw [he] at h ⊢
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [Strings.lastRunesFrom]
  have : Strings.decodeLastAt s.data (e + 1) = (runeOf s.data[e]!, 1) := by
    unfold Strings.decodeLastAt
    simp only [Nat.add_sub_cancel, hg]
    rw [ite_eq_left (by omega)]
  simp [this]

/-- A rune of a string is the byte, if the byte is ASCII. -/
theorem rune_val {s : GoString} {r : Int64} {c : Int32} (h : (r, c) ∈ s.runes) :
    ∃ k : Nat, r.toInt = k ∧ k < s.data.size ∧ ((s.data[k]!).toNat < 128 → c = runeOf s.data[k]!) := by
  obtain ⟨k, h1, h2, _, h3⟩ := rune_byte s h
  refine ⟨k, h1, h2, fun h => Int32.toInt_inj.mp ?_⟩
  rw [h3 h, ofNat_toInt (by omega)]

/-- The index of the first byte that `f` accepts. -/
theorem index_at (s : Slice UInt8) (f : Int32 → GoM Bool) (g : Int32 → Bool) (hg : ∀ c, f c = pure (g c))
    (p : Nat) (hp : p < s.data.size) (h0 : ∀ k ≤ p, (s.data[k]!).toNat < 128)
    (h1 : g (runeOf s.data[p]!) = true) (h2 : ∀ k < p, g (runeOf s.data[k]!) = false) :
    ⦃ True ⦄ Std.bytesIndexFunc s f ⦃ fun r => r.toInt = (p : Int) ⦄ := by
  apply Std.triple_of
  intro _
  have hz := s.size_lt
  obtain ⟨r, hr, a, b, c⟩ := GoM.ok_of_triple (Std.bytesIndexFunc_spec s f) (fun c => ⟨_, hg c⟩)
  have hv : ∀ c, GoM.valueD (f c) false = g c := fun c => by rw [hg]; rfl
  refine ⟨r, hr, ?_⟩
  have hm := rune_at (GoString.ofSlice s) hp (h0 p (Nat.le_refl _))
  have hi := ofNat64 (n := p) (by omega)
  by_cases hn : r.toInt = -1
  · have := b hn _ hm
    rw [hv] at this
    exact absurd (this.symm.trans h1) (by simp)
  · obtain ⟨x, m, hx, hb⟩ := c (by omega)
    obtain ⟨k, k1, k2, k3⟩ := rune_val m
    rcases Nat.lt_trichotomy k p with h | h | h
    · have := k3 (h0 k (Nat.le_of_lt h))
      rw [hv, this] at hx
      exact absurd ((h2 k h).symm.trans hx) (by simp)
    · rw [k1, h]
    · have := hb _ hm (by simp only [hi]; omega)
      rw [hv] at this
      exact absurd (this.symm.trans h1) (by simp)

theorem slice_ext {a b : Slice UInt8} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b; simp only [Slice.mk.injEq]; exact Array.toList_inj.mp h

theorem trimLeft_id (s : Slice UInt8) (f : Int32 → GoM Bool) (g : Int32 → Bool) (hg : ∀ c, f c = pure (g c))
    (h0 : 0 < s.data.size) (h1 : (s.data[0]!).toNat < 128) (h2 : g (runeOf s.data[0]!) = false) :
    ⦃ True ⦄ Std.bytesTrimLeftFunc s f ⦃ fun r => r = s ⦄ := by
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, _, _, k, _, h3, h4, _⟩ := GoM.ok_of_triple (Std.bytesTrimLeftFunc_spec s f) (fun c => ⟨_, hg c⟩)
  refine ⟨r, hr, slice_ext ?_⟩
  have hv : ∀ c, GoM.valueD (f c) false = g c := fun c => by rw [hg]; rfl
  by_cases hk : k = 0
  · rw [hk] at h3; exact h3
  · have := h4 _ (rune_at (GoString.ofSlice s) h0 h1) (by simp only [ofNat64 (n := 0) (by decide)]; omega)
    rw [hv] at this
    exact absurd (h2.symm.trans this) (by simp)

theorem str_ext {a b : GoString} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b; simp only [GoString.mk.injEq]; exact Array.toList_inj.mp h

theorem trimRight_id (s : GoString) (f : Int32 → GoM Bool) (g : Int32 → Bool) (hg : ∀ c, f c = pure (g c))
    (h0 : 0 < s.data.size) (h1 : (s.data[s.data.size - 1]!).toNat < 128)
    (h2 : g (runeOf s.data[s.data.size - 1]!) = false) :
    ⦃ True ⦄ Std.stringsTrimRightFunc s f ⦃ fun r => r = s ⦄ := by
  apply Std.triple_of
  intro _
  have hz := s.size_lt
  obtain ⟨r, hr, _, k, hk, h3, h4, _⟩ := GoM.ok_of_triple (Std.stringsTrimRightFunc_spec s f) (fun c => ⟨_, hg c⟩)
  refine ⟨r, hr, str_ext ?_⟩
  have hv : ∀ c, GoM.valueD (f c) false = g c := fun c => by rw [hg]; rfl
  have hk : k ≤ s.data.size := hk
  by_cases hk' : k = s.data.size
  · rw [h3, List.take_of_length_le (by rw [Array.length_toList]; omega)]
  · have := h4 _ (last_rune s h0 h1) (by simp only [ofNat64 (n := s.data.size - 1) (by omega)]; omega)
    rw [hv] at this
    exact absurd (h2.symm.trans this) (by simp)

theorem runes_ascii (b : Array UInt8) (h : ∀ x ∈ b.toList, x.toNat < 128) (i : Nat) :
    (GoString.runesFrom b i).map (·.2) = (b.toList.drop i).map runeOf := by
  induction hn : b.size - i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    rw [GoString.runesFrom]
    by_cases hi : i < b.size
    · have hd := h b[i] (by simp)
      rw [dite_eq_left hi, GoString.decodeAt_ascii b i hi hd, List.drop_eq_getElem_cons (by simpa using hi)]
      simp only [List.map_cons, Array.getElem_toList]
      rw [show max 1 1 = 1 from rfl, ih _ (by omega) (i + 1) rfl]
    · rw [dite_eq_right hi, List.drop_eq_nil_of_le (by simpa using hi)]; rfl

theorem encode_ascii (x : UInt8) (h : x.toNat < 128) : GoString.encodeRune (runeOf x) = [x] := by
  unfold GoString.encodeRune
  rw [ofNat_toInt (by omega)]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

/-- `string([]rune(s))` is `s`. -/
theorem runes_back (s : GoString) (h : ∀ x ∈ s.data.toList, x.toNat < 128) :
    GoString.ofRunesBytes (GoString.toRunes s) = s.data.toList := by
  have h1 : (GoString.toRunes s).data.toList = s.data.toList.map runeOf := by
    rw [(GoString.toRunes_spec s).1]
    have := runes_ascii s.data h 0
    simp only [GoString.runes, List.map_map] at *
    exact this
  unfold GoString.ofRunesBytes
  rw [h1, List.map_map]
  have : s.data.toList.map (GoString.encodeRune ∘ runeOf) = s.data.toList.map (fun x => [x]) :=
    List.map_congr_left fun x hx => encode_ascii x (h x hx)
  rw [this]
  generalize s.data.toList = l
  induction l <;> simp_all

/-- An input without a carriage return is not changed. -/
theorem crlf_id (s : Slice UInt8) (hs : s.data.size ≤ 2 ^ 60) (h : 13 ∉ s.data.toList) :
    ⦃ True ⦄ Std.bytesReplace s (GoString.toSlice (GoString.ofList [13, 10])) (GoString.toSlice (GoString.ofList [10])) (-1)
    ⦃ fun r => r = s ⦄ := by
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, he, _⟩ := GoM.ok_of_triple (Std.bytesReplace_spec s (GoString.toSlice (GoString.ofList [13, 10]))
    (GoString.toSlice (GoString.ofList [10])) (-1)) (.inr (.inr (by decide)))
  refine ⟨r, hr, ?_⟩
  rw [he]
  obtain ⟨P, h1, h2, h3, _⟩ := Strings.replace_parts (Bytes.str s)
    (Bytes.str (GoString.toSlice (GoString.ofList [13, 10]))) (Bytes.str (GoString.toSlice (GoString.ofList [10])))
    (Int64.toInt (-1)) (by decide) (by
      show (s.data.size + 1) * (1 + 1) < 2 ^ 63
      omega)
  apply slice_ext
  refine Eq.trans h2 ?_
  have h1 : s.data.toList = List.intercalate [13, 10] P := h1
  match P, h1, h3 with
  | [p], h1, _ => rw [h1]; simp [List.intercalate, List.intersperse]
  | p :: q :: t, h1, _ =>
    exfalso; apply h; rw [h1]; simp [List.intercalate, List.intersperse]

/-! ## A simple line -/

/-- A byte of a simple name: a letter, a digit, `_` or `.`. -/
def nameByte (b : UInt8) : Bool :=
  b == 46 || (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || b == 95 || (97 ≤ b && b ≤ 122)

/-- A byte of a simple value: visible ASCII, but not `"`, `#`, `$` or `'`. -/
def valueByte (b : UInt8) : Bool :=
  33 ≤ b && b ≤ 126 && b != 34 && b != 35 && b != 36 && b != 39

theorem all_bytes {p : UInt8 → Prop} (h : ∀ n : Fin 256, p (UInt8.ofNat n.val)) (b : UInt8) : p b := by
  have := h ⟨b.toNat, b.toNat_lt⟩
  simpa using this

/-- Whether `unicode.IsSpace`, `unicode.IsLetter` and `unicode.IsNumber` accept `r`. -/
def space (r : Int32) : Bool := GoM.valueD (Go2Lean.Unicode.IsSpace r) false
def letter (r : Int32) : Bool := GoM.valueD (Go2Lean.Unicode.IsLetter r) false
def number (r : Int32) : Bool := GoM.valueD (Go2Lean.Unicode.IsNumber r) false

theorem space_eq (r : Int32) : Go2Lean.Unicode.IsSpace r = pure (space r) := by
  obtain ⟨v, h⟩ := uSpace_returns r
  unfold space; rw [h]; rfl

theorem letter_eq (r : Int32) : Go2Lean.Unicode.IsLetter r = pure (letter r) := by
  obtain ⟨v, h, _⟩ := GoM.ok_of_triple (Go2Lean.Unicode.IsLetter.correct r) trivial
  unfold letter; rw [h]; rfl

theorem number_eq (r : Int32) : Go2Lean.Unicode.IsNumber r = pure (number r) := by
  obtain ⟨v, h, _⟩ := GoM.ok_of_triple (Go2Lean.Unicode.IsNumber.correct r) trivial
  unfold number; rw [h]; rfl

/-- The test of `isSpace`. -/
def pspace (r : Int32) : Bool :=
  decide ((r = 9) ∨ (r = 11) ∨ (r = 12) ∨ (r = 13) ∨ (r = 32) ∨ (r = 133) ∨ (r = 160))

theorem pspace_eq (r : Int32) : isSpace r = pure (pspace r) := isSpace_eq r

theorem name_facts (b : UInt8) (h : nameByte b = true) :
    b.toNat < 128 ∧ b ≠ 35 ∧ b ≠ 58 ∧ b ≠ 61 ∧ b ≠ 13 ∧ space (runeOf b) = false ∧ pspace (runeOf b) = false ∧
      (b ≠ 95 → letter (runeOf b) = true ∨ number (runeOf b) = true ∨ runeOf b = 46) := by
  revert b
  apply all_bytes
  decide +kernel

theorem value_facts (b : UInt8) (h : valueByte b = true) :
    b.toNat < 128 ∧ b ≠ 34 ∧ b ≠ 35 ∧ b.toNat ≠ 36 ∧ b ≠ 39 ∧ b ≠ 10 ∧ b ≠ 13 ∧ pspace (runeOf b) = false := by
  revert b
  apply all_bytes
  decide +kernel

/-- `src` is the line `K=V` and the end of the line. -/
structure Line (K V : List UInt8) (src : Slice UInt8) : Prop where
  bytes : src.data.toList = K ++ 61 :: (V ++ [10])
  key : K ≠ []
  name : ∀ b ∈ K, nameByte b = true
  value : V ≠ []
  plain : ∀ b ∈ V, valueByte b = true
  small : src.data.size ≤ 2 ^ 60

theorem getElem!_toList (a : Array UInt8) (i : Nat) : a[i]! = a.toList[i]! := by
  simp [getElem!_def]

theorem list_ext {a : Array UInt8} {l : List UInt8} (hs : a.size = l.length)
    (hv : ∀ k : Nat, k < a.size → a[k]! = l[k]!) : a.toList = l := by
  apply List.ext_getElem
  · rw [Array.length_toList]; exact hs
  · intro i h1 h2
    have := hv i (by rw [Array.length_toList] at h1; exact h1)
    rw [getElem!_toList] at this
    simp only [getElem!_def] at this
    rwa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this

section line
variable {K V : List UInt8} {src : Slice UInt8} (h : Line K V src)
include h

theorem Line.size : src.data.size = K.length + V.length + 2 := by
  rw [← Array.length_toList, h.bytes]; simp; omega

theorem Line.at_key {i : Nat} (hi : i < K.length) : nameByte src.data[i]! = true := by
  apply h.name
  rw [getElem!_toList, h.bytes]
  simp [getElem!_def, List.getElem?_append_left hi, hi]

theorem Line.at_eq : src.data[K.length]! = 61 := by
  rw [getElem!_toList, h.bytes]; simp [getElem!_def]

theorem Line.zero : 0 < K.length := List.length_pos_iff.mpr h.key

theorem Line.key_eq {s : Slice UInt8} (hs : (s.data.size : Int) = K.length)
    (hv : ∀ k : Nat, k < s.data.size → s.data[k]! = src.data[k]!) : s.data.toList = K := by
  apply list_ext (by omega)
  intro i hi
  rw [hv i hi, getElem!_toList, h.bytes]
  simp only [getElem!_def, List.getElem?_append_left (show i < K.length by omega)]

theorem Line.rest_eq {s : Slice UInt8} (hs : (s.data.size : Int) = src.data.size - (K.length + 1))
    (hv : ∀ k : Nat, k < s.data.size → s.data[k]! = src.data[K.length + 1 + k]!) : s.data.toList = V ++ [10] := by
  have hz := h.size
  apply list_ext (by simp; omega)
  intro i hi
  rw [hv i hi, getElem!_toList, h.bytes]
  have e : (K ++ 61 :: (V ++ [10]))[K.length + 1 + i]? = (V ++ [10])[i]? := by
    rw [List.getElem?_append_right (by omega), show K.length + 1 + i - K.length = i + 1 by omega]
    rfl
  simp only [getElem!_def, e]

end line

/-! ### The start of the line -/

theorem slice_all {s r : Slice UInt8} (hs : (r.data.size : Int) = s.data.size - 0)
    (hv : ∀ k : Nat, k < r.data.size → r.data[k]! = s.data[0 + k]!) : r = s := by
  apply slice_ext
  apply list_ext (by simp; omega)
  intro i hi
  rw [hv i hi, getElem!_toList, Nat.zero_add]

theorem slice_all' {s r : Slice UInt8} {p : Int64} (hp : p.toInt = 0)
    (h : (r.data.size : Int) = s.data.size - p.toInt ∧
      ∀ k : Nat, k < r.data.size → r.data[k]! = s.data[p.toInt.toNat + k]!) : r = s := by
  rw [hp] at h; exact slice_all h.1 h.2

theorem nonSpace_zero (s : Slice UInt8) :
    ⦃ 0 < s.data.size ∧ (s.data[0]!).toNat < 128 ∧ space (runeOf s.data[0]!) = false ⦄ indexOfNonSpaceChar s
    ⦃ fun r => r.toInt = 0 ⦄ := by
  apply Std.triple_of
  intro ⟨h0, h1, h2⟩
  unfold indexOfNonSpaceChar
  obtain ⟨r, hr, h⟩ := GoM.ok_of_triple (index_at s (fun r => do return !(← Go2Lean.Unicode.IsSpace r)) (fun c => !space c)
    (fun c => by simp only [space_eq]; rfl) 0 h0 (fun k hk => by rw [show k = 0 by omega]; exact h1)
    (by simp [h2]) (fun k hk => by omega)) trivial
  exact ⟨r, by rw [hr]; rfl, h⟩

theorem start_id {src : Slice UInt8} (h0 : 0 < src.data.size) (h1 : (src.data[0]!).toNat < 128)
    (h2 : space (runeOf src.data[0]!) = false) (h3 : src.data[0]! ≠ 35) :
    ⦃ True ⦄ getStatementStart src ⦃ fun r => r = src ⦄ := by
  rw [getStatementStart]
  try dsimp only
  vcgen [nonSpace_zero, isCharFunc, getStatementStart_weak]
  all_goals try simp only [Slice.toInt_len, Slice.size, Go2Lean.natCast_eq_cast, eq_neg_one, i0, n0] at *
  all_goals try omega
  all_goals have e := slice_all' ‹_› ‹_ = _ - _ ∧ _›
  case vc10 => exact e
  all_goals
    rename ¬ ¬ _ = (35 : UInt8) => hq
    exact absurd (by rw [e]; exact h3) hq

/-- The end of a line. -/
def newline : Slice UInt8 := ⟨#[10], by decide⟩

theorem start_newline : ⦃ True ⦄ getStatementStart newline ⦃ fun r => r.data.size = 0 ⦄ := by
  have h : ⦃ True ⦄ indexOfNonSpaceChar newline ⦃ fun r => r.toInt = -1 ⦄ := by
    apply Std.triple_of
    intro _
    obtain ⟨r, hr, a, _, c⟩ := GoM.ok_of_triple (Std.bytesIndexFunc_spec newline
      (fun r => do return !(← Go2Lean.Unicode.IsSpace r))) (fun c => ⟨!space c, by simp only [space_eq]; rfl⟩)
    refine ⟨r, by unfold indexOfNonSpaceChar; rw [hr]; rfl, ?_⟩
    have a : -1 ≤ r.toInt ∧ r.toInt < 1 := a
    by_cases hn : r.toInt = -1
    · exact hn
    · obtain ⟨x, m, hx, _⟩ := c (by omega)
      obtain ⟨k, k1, k2, k3⟩ := rune_val m
      have : k = 0 := by omega
      subst this
      rw [k3 (by decide)] at hx
      exact absurd hx (by decide +kernel)
  rw [getStatementStart]
  try dsimp only
  vcgen [h, isCharFunc, getStatementStart_weak]
  case vc1 => rfl
  all_goals exact absurd ((eq_neg_one _).mpr ‹_›) ‹¬ _›

/-! ### The key -/

theorem trimSpace_id (s : Slice UInt8) :
    ⦃ 0 < s.data.size ∧ (s.data[0]!).toNat < 128 ∧ pspace (runeOf s.data[0]!) = false ⦄ Std.bytesTrimLeftFunc s isSpace
    ⦃ fun r => r = s ⦄ :=
  Std.triple_of fun ⟨h0, h1, h2⟩ => GoM.ok_of_triple (trimLeft_id s isSpace pspace pspace_eq h0 h1 h2) trivial

theorem indexSpace_ne (s : Slice UInt8) :
    ⦃ 0 < s.data.size ∧ (s.data[0]!).toNat < 128 ∧ pspace (runeOf s.data[0]!) = false ⦄ Std.bytesIndexFunc s isSpace
    ⦃ fun r => ¬ r = 0 ⦄ := by
  apply Std.triple_of
  intro ⟨h0, h1, h2⟩
  obtain ⟨r, hr, _, _, c⟩ := GoM.ok_of_triple (Std.bytesIndexFunc_spec s isSpace) (fun c => ⟨_, pspace_eq c⟩)
  refine ⟨r, hr, fun e => ?_⟩
  obtain ⟨x, m, hx, _⟩ := c (by rw [e]; decide)
  obtain ⟨k, k1, _, k3⟩ := rune_val m
  have : k = 0 := by rw [e] at k1; have : (0 : Int) = k := k1; omega
  subst this
  rw [k3 h1, pspace_eq] at hx
  exact absurd (h2.symm.trans hx) (by simp)

theorem trimKey_id (s : GoString) :
    ⦃ 0 < s.data.size ∧ (s.data[s.data.size - 1]!).toNat < 128 ∧ space (runeOf s.data[s.data.size - 1]!) = false ⦄
    Std.stringsTrimRightFunc s Go2Lean.Unicode.IsSpace ⦃ fun r => r = s ⦄ :=
  Std.triple_of fun ⟨h0, h1, h2⟩ => GoM.ok_of_triple (trimRight_id s _ space space_eq h0 h1 h2) trivial

theorem isLetter_exact (r : Int32) : ⦃ True ⦄ Go2Lean.Unicode.IsLetter r ⦃ fun b => b = letter r ⦄ :=
  Std.triple_of fun _ => ⟨_, letter_eq r, rfl⟩

theorem isNumber_exact (r : Int32) : ⦃ True ⦄ Go2Lean.Unicode.IsNumber r ⦃ fun b => b = number r ⦄ :=
  Std.triple_of fun _ => ⟨_, number_eq r, rfl⟩

theorem isSpace_exact (r : Int32) : ⦃ True ⦄ isSpace r ⦃ fun b => b = pspace r ⦄ :=
  Std.triple_of fun _ => ⟨_, pspace_eq r, rfl⟩

/-- What is after the prefix `export` of a line does not start with a space. -/
theorem Line.export {K V : List UInt8} {src t : Slice UInt8} (h : Line K V src)
    (ht : [101, 120, 112, 111, 114, 116] ++ t.data.toList = src.data.toList) :
    0 < t.data.size ∧ (t.data[0]!).toNat < 128 ∧ pspace (runeOf t.data[0]!) = false := by
  have hb := h.bytes
  have hn := h.name
  rw [← ht] at hb
  have key : ∀ (x : UInt8) (l : List UInt8), t.data.toList = x :: l → x.toNat < 128 → pspace (runeOf x) = false →
      0 < t.data.size ∧ (t.data[0]!).toNat < 128 ∧ pspace (runeOf t.data[0]!) = false := by
    intro x l e h1 h2
    have e0 : t.data[0]! = x := by rw [getElem!_toList, e]; rfl
    refine ⟨by rw [← Array.length_toList, e]; simp, ?_⟩
    rw [e0]; exact ⟨h1, h2⟩
  match K, hb, hn with
  | [], hb, _ => simp at hb
  | [_], hb, _ => simp at hb
  | [_, _], hb, _ => simp at hb
  | [_, _, _], hb, _ => simp at hb
  | [_, _, _, _], hb, _ => simp at hb
  | [_, _, _, _, _], hb, _ => simp at hb
  | [_, _, _, _, _, _], hb, _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hb
    exact key _ _ hb.2.2.2.2.2.2 (by decide) (by decide +kernel)
  | _ :: _ :: _ :: _ :: _ :: _ :: x :: l, hb, hn =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hb
    have f := name_facts x (hn x (by simp))
    exact key _ _ hb.2.2.2.2.2.2 f.1 f.2.2.2.2.2.2.1

theorem hasPrefix_exact (s p : Slice UInt8) :
    ⦃ True ⦄ Std.bytesHasPrefix s p ⦃ fun b => b = Bytes.hasPrefix s p ⦄ := by
  vcgen [Std.bytesHasPrefix_spec]

theorem export_line {K V : List UInt8} {src : Slice UInt8} (h : Line K V src) :
    ⦃ Bytes.hasPrefix src (GoString.toSlice (GoString.ofList [101, 120, 112, 111, 114, 116])) = true ⦄
    Std.bytesTrimPrefix src (GoString.toSlice (GoString.ofList [101, 120, 112, 111, 114, 116]))
    ⦃ fun t => 0 < t.data.size ∧ (t.data[0]!).toNat < 128 ∧ pspace (runeOf t.data[0]!) = false ⦄ := by
  apply Std.triple_of
  intro hp
  obtain ⟨t, ht, _, h1, _⟩ := GoM.ok_of_triple (Std.bytesTrimPrefix_spec src
    (GoString.toSlice (GoString.ofList [101, 120, 112, 111, 114, 116]))) trivial
  exact ⟨t, ht, h.export (h1 hp).1⟩

theorem len_zero {s : Slice UInt8} (h : s.len = 0) : s.data.size = 0 := by
  have := s.toInt_len
  rw [h] at this
  exact (Int.ofNat_inj.mp this).symm

/-- The loop over the key of a line. -/
def NameInv (K : List UInt8) (done : Bool)
    (q : GoString × Option (GoString × Slice UInt8 × Option Err) × Int64 × Int64) : Prop :=
  q.2.1 = none ∧ (done = false → 0 ≤ q.2.2.2.toInt ∧ q.2.2.2.toInt ≤ K.length) ∧
    (done = true → q.1.data.toList = K ∧ q.2.2.1.toInt = K.length + 1)

theorem name_swap (K : List UInt8) (l : Lean.Loop)
    (init : GoString × Option (GoString × Slice UInt8 × Option Err) × Int64 × Int64)
    (f : Unit → _ → GoM (ForInStep _)) (I : Bool → _ → Prop) (m : _ → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk (NameInv K)) m := rfl

/-- What a step of the loop over the key of a line sees. -/
theorem Line.loop {K V : List UInt8} {src : Slice UInt8} (h : Line K V src) {m : Prop} {k : GoString}
    {r : Option (GoString × Slice UInt8 × Option Err)} {o i : Int64} (hi : m ∧ NameInv K false (k, r, o, i))
    (hl : i.toInt < src.data.size) :
    r = none ∧ 0 ≤ i.toInt ∧ (i + 1).toInt = i.toInt + 1 ∧ pspace (runeOf src.data[i.toInt.toNat]!) = false ∧
      src.data[i.toInt.toNat]! ≠ 58 ∧ i.toInt ≤ K.length ∧ (src.data[i.toInt.toNat]! = 61 → i.toInt = K.length) ∧
      (src.data[i.toInt.toNat]! ≠ 61 → i.toInt < K.length ∧ (src.data[i.toInt.toNat]! ≠ 95 →
        letter (runeOf src.data[i.toInt.toNat]!) = true ∨ number (runeOf src.data[i.toInt.toNat]!) = true ∨
          runeOf src.data[i.toInt.toNat]! = 46)) := by
  obtain ⟨_, h1, h2, _⟩ := hi
  have ⟨h2, h3⟩ := h2 rfl
  have hz := h.size
  have hs := h.small
  simp only at h1 h2 h3
  refine ⟨h1, h2, succ' h2 (by omega), ?_⟩
  by_cases hq : i.toInt = K.length
  · have : src.data[i.toInt.toNat]! = 61 := by rw [show i.toInt.toNat = K.length by omega]; exact h.at_eq
    rw [this]
    exact ⟨by decide +kernel, by decide, h3, fun _ => hq, fun h => absurd rfl h⟩
  · obtain ⟨_, _, f1, f2, _, _, f3, f4⟩ := name_facts _ (h.at_key (i := i.toInt.toNat) (by omega))
    exact ⟨f3, f1, h3, fun h => absurd h f2, fun _ => ⟨by omega, f4⟩⟩

theorem Line.last {K V : List UInt8} {src : Slice UInt8} (h : Line K V src) {k : GoString} (hk : k.data.toList = K) :
    0 < k.data.size ∧ (k.data[k.data.size - 1]!).toNat < 128 ∧ space (runeOf k.data[k.data.size - 1]!) = false := by
  have h0 := h.zero
  have hs : k.data.size = K.length := by rw [← hk, Array.length_toList]
  have hn : nameByte k.data[k.data.size - 1]! = true := by
    apply h.name
    rw [getElem!_toList, hk]
    simp only [getElem!_def, hs, List.getElem?_eq_getElem (show K.length - 1 < K.length by omega)]
    exact List.getElem_mem _
  obtain ⟨f1, _, _, _, _, f2, _⟩ := name_facts _ hn
  exact ⟨by omega, f1, f2⟩

theorem Line.rest {K V : List UInt8} {src t : Slice UInt8} {o : Int64} (h : Line K V src)
    (ho : o.toInt = K.length + 1)
    (ht : (t.data.size : Int) = src.data.size - o.toInt ∧
      ∀ k : Nat, k < t.data.size → t.data[k]! = src.data[o.toInt.toNat + k]!) :
    0 < t.data.size ∧ (t.data[0]!).toNat < 128 ∧ pspace (runeOf t.data[0]!) = false ∧ t.data.toList = V ++ [10] := by
  have hz := h.size
  have he := h.rest_eq (s := t) (by omega) (fun k hk => by rw [ht.2 k hk, show o.toInt.toNat = K.length + 1 by omega])
  have hv0 := List.length_pos_iff.mpr h.value
  have hv : valueByte t.data[0]! = true := by
    apply h.plain
    rw [getElem!_toList, he]
    simp [getElem!_def, List.getElem?_append_left hv0, hv0]
  obtain ⟨f1, _, _, _, _, _, _, f2⟩ := value_facts _ hv
  exact ⟨by omega, f1, f2, he⟩

theorem locateKeyName_line {K V : List UInt8} {src : Slice UInt8} (h : Line K V src) :
    ⦃ True ⦄ locateKeyName src
    ⦃ fun r => r.1.data.toList = K ∧ r.2.1.data.toList = V ++ [10] ∧ r.2.2 = none ⦄ := by
  unfold locateKeyName
  simp only []
  simp only [name_swap K]
  vcgen [trimSpace_id, hasPrefix_exact, export_line h, -Std.bytesHasPrefix_spec, -Std.bytesTrimPrefix_spec, indexSpace_ne, trimKey_id, isLetter_exact, isNumber_exact, isSpace_exact,
    -Std.bytesTrimLeftFunc_spec, -Std.bytesIndexFunc_spec, -Std.stringsTrimRightFunc_spec,
    -Std.stringsTrimRightFunc_exact_spec, -Go2Lean.Unicode.IsLetter.correct,
    -Go2Lean.Unicode.IsNumber.correct]
  all_goals try contradiction
  all_goals have hz := h.size
  all_goals have h0 := h.zero
  all_goals try simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure,
    Lean.Order.CompleteLattice.ofProp_prop_eq, Slice.toInt_len, Slice.size, Go2Lean.natCast_eq_cast, i0, n0, ge_iff_le,
    Int64.lt_iff_toInt_lt, conv_eq] at *
  all_goals try omega
  all_goals try have q := h.loop ‹_› ‹_›
  all_goals try omega
  all_goals try (have := len_zero ‹_›; omega)
  all_goals try exact ⟨rfl, fun _ => ⟨Int.le_refl _, Int.natCast_nonneg _⟩, by simp⟩
  case vc2 => exact (name_facts _ (h.at_key h0)).1
  case vc3 => exact (name_facts _ (h.at_key h0)).2.2.2.2.2.2.1
  all_goals try exact (And.right (And.right ‹_ ∧ _ ∧ _›))
  all_goals try
    have hd := ‹NameInv K true _›
    obtain ⟨d1, _, d2⟩ := hd
    have ⟨d2, d3⟩ := d2 rfl
    simp only at d1 d2 d3
  all_goals try omega
  all_goals try exact d2
  all_goals try exact absurd (d1.symm.trans ‹_ = some _›) (by simp)
  all_goals try exact (h.last d2).1
  all_goals try exact (h.last d2).2.1
  all_goals try exact (h.last d2).2.2
  all_goals try exact (h.rest d3 ‹_›).1
  all_goals try exact (h.rest d3 ‹_›).2.1
  all_goals try exact (h.rest d3 ‹_›).2.2.1
  all_goals try exact (h.rest d3 ‹_›).2.2.2
  case vc80 | vc115 =>
    have hn := (And.right ‹_ ∧ NameInv K false _›).2.1 rfl
    simp only at hn
    omega
  all_goals obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := q
  case vc67 | vc102 => exact absurd (q4.symm.trans ‹pspace _ = true›) (by simp)
  case vc71 | vc106 =>
    have hi := q7 (Or.resolve_right ‹_ ∨ _› q5)
    have hs := ‹(_ = _ - (0 : Int)) ∧ _›
    exact ⟨q1, by simp, fun _ => ⟨h.key_eq (by omega) (fun k hk => by rw [hs.2 k hk, Nat.zero_add]),
      by simp only; omega⟩⟩
  all_goals have hq := q8 fun e => ‹¬ (_ ∨ _)› (.inl e)
  case vc79 | vc114 =>
    rename ¬ (_ || _) = true => hb
    rcases hq.2 ‹¬ _ = (95 : UInt8)› with e | e | e
    · exact absurd e ‹¬ letter _ = true›
    · exact absurd (by rw [e]; rfl) hb
    · exact absurd (by rw [e]; simp) hb
  all_goals exact ⟨q1, fun _ => ⟨by simp only; omega, by simp only; omega⟩, by simp⟩

/-! ### The value -/

theorem trimLeftStr_id (s : GoString) (f : Int32 → GoM Bool) (g : Int32 → Bool) (hg : ∀ c, f c = pure (g c))
    (h0 : 0 < s.data.size) (h1 : (s.data[0]!).toNat < 128) (h2 : g (runeOf s.data[0]!) = false) :
    Std.stringsTrimLeftFunc s f = pure s := by
  obtain ⟨r, hr, _, _, k, _, h3, h4, _⟩ := GoM.ok_of_triple (Std.stringsTrimLeftFunc_exact_spec s f) (fun c => ⟨_, hg c⟩)
  rw [hr]
  congr 1
  apply str_ext
  have hv : ∀ c, GoM.valueD (f c) false = g c := fun c => by rw [hg]; rfl
  by_cases hk : k = 0
  · rw [hk] at h3; exact h3
  · have := h4 _ (rune_at s h0 h1) (by simp only [ofNat64 (n := 0) (by decide)]; omega)
    rw [hv] at this
    exact absurd (h2.symm.trans this) (by simp)

theorem trimLine_id (s : GoString) :
    ⦃ 0 < s.data.size ∧ ((s.data[0]!).toNat < 128 ∧ pspace (runeOf s.data[0]!) = false) ∧
      (s.data[s.data.size - 1]!).toNat < 128 ∧ pspace (runeOf s.data[s.data.size - 1]!) = false ⦄
    Std.stringsTrimFunc s isSpace ⦃ fun r => r = s ⦄ := by
  apply Std.triple_of
  intro ⟨h0, ⟨h1, h2⟩, h3, h4⟩
  obtain ⟨r, hr, e⟩ := GoM.ok_of_triple (trimRight_id s isSpace pspace pspace_eq h0 h3 h4) trivial
  refine ⟨r, ?_, e⟩
  unfold Std.stringsTrimFunc
  rw [trimLeftStr_id s isSpace pspace pspace_eq h0 h1 h2]
  exact hr

/-- `src` is the value `V` and the end of the line. -/
structure Value (V : List UInt8) (src : Slice UInt8) : Prop where
  bytes : src.data.toList = V ++ [10]
  value : V ≠ []
  plain : ∀ b ∈ V, valueByte b = true
  small : src.data.size ≤ 2 ^ 60

section value
variable {V : List UInt8} {src : Slice UInt8} (h : Value V src)
include h

theorem Value.size : src.data.size = V.length + 1 := by
  rw [← Array.length_toList, h.bytes]; simp

theorem Value.zero : 0 < V.length := List.length_pos_iff.mpr h.value

theorem Value.at {i : Nat} (hi : i < V.length) : valueByte src.data[i]! = true := by
  apply h.plain
  rw [getElem!_toList, h.bytes]
  simp only [getElem!_def, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  exact List.getElem_mem _

theorem Value.at_end : src.data[V.length]! = 10 := by
  rw [getElem!_toList, h.bytes]; simp [getElem!_def]

theorem Value.lineEnd : ⦃ True ⦄ Std.bytesIndexFunc src isLineEnd ⦃ fun r => r.toInt = (V.length : Int) ⦄ := by
  have hz := h.size
  apply index_at src isLineEnd (fun r => decide (r = 10 ∨ r = 13)) isLineEnd_eq V.length (by omega)
  · intro k hk
    by_cases he : k = V.length
    · rw [he, h.at_end]; decide
    · exact (value_facts _ (h.at (by omega))).1
  · rw [h.at_end]; decide
  · intro k hk
    have f := value_facts _ (h.at hk)
    generalize src.data[k]! = b at f
    have key : ∀ b : UInt8, b ≠ 10 ∧ b ≠ 13 → decide (runeOf b = 10 ∨ runeOf b = 13) = false := by
      apply all_bytes; decide +kernel
    exact key b ⟨f.2.2.2.2.2.1, f.2.2.2.2.2.2.1⟩

theorem Value.head {s : Slice UInt8} {o : Int64} (ho : o.toInt = V.length)
    (hs : (s.data.size : Int) = o.toInt - 0 ∧ ∀ k : Nat, k < s.data.size → s.data[k]! = src.data[0 + k]!) :
    s.data.toList = V := by
  apply list_ext (by omega)
  intro i hi
  rw [hs.2 i hi, getElem!_toList, h.bytes, Nat.zero_add]
  simp only [getElem!_def, List.getElem?_append_left (show i < V.length by omega)]

theorem Value.tail {s : Slice UInt8} {o : Int64} (ho : o.toInt = V.length)
    (hs : (s.data.size : Int) = src.data.size - o.toInt ∧
      ∀ k : Nat, k < s.data.size → s.data[k]! = src.data[o.toInt.toNat + k]!) :
    s.data.toList = [10] := by
  have hz := h.size
  apply list_ext (by simp; omega)
  intro i hi
  have : i = 0 := by omega
  subst this
  rw [hs.2 0 hi, show o.toInt.toNat + 0 = V.length by omega, h.at_end]
  rfl

theorem Value.line {s : Slice UInt8} (hs : s.data.toList = V) :
    (GoString.toRunes (GoString.ofSlice s)).data.size = V.length ∧
      ∀ k : Nat, k < V.length → (GoString.toRunes (GoString.ofSlice s)).data[k]! ≠ 35 := by
  have ha : ∀ x ∈ s.data.toList, x.toNat < 128 := fun x hx => (value_facts x (h.plain x (hs ▸ hx))).1
  have h1 : (GoString.toRunes (GoString.ofSlice s)).data.toList = V.map runeOf := by
    rw [(GoString.toRunes_spec _).1, ← hs]
    have := runes_ascii s.data ha 0
    simp only [GoString.runes, List.map_map] at *
    exact this
  refine ⟨by rw [← Array.length_toList, h1, List.length_map], fun k hk => ?_⟩
  have e : (GoString.toRunes (GoString.ofSlice s)).data[k]! = runeOf V[k] := by
    have : (GoString.toRunes (GoString.ofSlice s)).data.toList[k]! = runeOf V[k] := by
      rw [h1]; simp [getElem!_def, hk]
    rw [← this]; simp [getElem!_def]
  rw [e]
  have key : ∀ b : UInt8, valueByte b = true → runeOf b ≠ 35 := by
    apply all_bytes; decide +kernel
  exact key _ (h.plain _ (List.getElem_mem _))

theorem Value.back {s : Slice UInt8} {p : Slice Int32} {o : Int64} {v : GoString} (hs : s.data.toList = V)
    (ho : o.toInt = V.length)
    (hp : (p.data.size : Int) = o.toInt - 0 ∧
      ∀ k : Nat, k < p.data.size → p.data[k]! = (GoString.toRunes (GoString.ofSlice s)).data[0 + k]!)
    (hv : v.data.toList = GoString.ofRunesBytes p ∧ v.data.size ≤ 4 * p.data.size) : v.data.toList = V := by
  have ha : ∀ x ∈ s.data.toList, x.toNat < 128 := fun x hx => (value_facts x (h.plain x (hs ▸ hx))).1
  have hl := (h.line hs).1
  have e : p.data.toList = (GoString.toRunes (GoString.ofSlice s)).data.toList := by
    apply List.ext_getElem
    · simp only [Array.length_toList]; omega
    · intro i h1 h2
      have := hp.2 i (by rw [Array.length_toList] at h1; exact h1)
      rw [Nat.zero_add] at this
      simp only [Array.length_toList] at h1 h2
      simpa [getElem!_def, h1, h2] using this
  rw [hv.1, GoString.ofRunesBytes, e]
  exact (runes_back (GoString.ofSlice s) ha).trans hs

theorem Value.str {v : GoString} (hv : v.data.toList = V) :
    0 < v.data.size ∧ ((v.data[0]!).toNat < 128 ∧ pspace (runeOf v.data[0]!) = false) ∧
      ((v.data[v.data.size - 1]!).toNat < 128 ∧ pspace (runeOf v.data[v.data.size - 1]!) = false) ∧
      ∀ x ∈ v.data.toList, x.toNat < 128 ∧ x.toNat ≠ 36 := by
  have h0 := h.zero
  have hs : v.data.size = V.length := by rw [← hv, Array.length_toList]
  have key : ∀ i : Nat, i < V.length → (v.data[i]!).toNat < 128 ∧ pspace (runeOf v.data[i]!) = false := by
    intro i hi
    have hn : valueByte v.data[i]! = true := by
      apply h.plain
      rw [getElem!_toList, hv]
      simp only [getElem!_def, List.getElem?_eq_getElem hi]
      exact List.getElem_mem _
    have f := value_facts _ hn
    exact ⟨f.1, f.2.2.2.2.2.2.2⟩
  refine ⟨by omega, key 0 h0, key _ (by omega), fun x hx => ?_⟩
  have f := value_facts x (h.plain x (hv ▸ hx))
  exact ⟨f.1, f.2.2.2.1⟩

end value

theorem len_zero' {s : Slice Int32} (h : s.len = 0) : s.data.size = 0 := by
  have := s.toInt_len
  rw [h] at this
  exact (Int.ofNat_inj.mp this).symm

/-- The loop back over the line: no comment is found. -/
def PlainInv (n : Nat) (q : Int64 × Int64) : Prop :=
  q.1.toInt = n ∧ -1 ≤ q.2.toInt ∧ q.2.toInt < n

theorem plain_swap (n : Nat) (l : Lean.Loop) (init : Int64 × Int64) (f : Unit → _ → GoM (ForInStep _)) (I : Bool → _ → Prop)
    (m : _ → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk fun _ => PlainInv n) m := rfl

theorem expandVariables_plain (v : GoString) (m : GoMap GoString GoString) :
    ⦃ ∀ x ∈ v.data.toList, x.toNat < 128 ∧ x.toNat ≠ 36 ⦄ expandVariables v m ⦃ fun r => r = v ⦄ :=
  Std.triple_of fun h => ⟨v, expandVariables_id v m fun x hx => (h x hx).2, rfl⟩

theorem quote_plain {V : List UInt8} {src : Slice UInt8} (h : Value V src) :
    ⦃ True ⦄ hasQuotePrefix src ⦃ fun r => r.2 = false ⦄ := by
  have hz := h.size
  have h0 := h.zero
  have f := value_facts _ (h.at h0)
  vcgen [hasQuotePrefix]
  all_goals try simp only [Slice.toInt_len, Slice.size, Go2Lean.natCast_eq_cast, i0, n0] at *
  all_goals try omega
  all_goals rcases ‹_ ∨ _› with e | e
  · exact absurd e f.2.1
  · exact absurd e f.2.2.2.2.1

/-- A value without quotes is not given to `expandEscapes`. -/
theorem expandEscapes_never (s : GoString) : ⦃ False ⦄ expandEscapes s ⦃ fun _ => True ⦄ := ⟨fun h => h.elim⟩

theorem extractVarValue_line {V : List UInt8} {src : Slice UInt8} (h : Value V src) (vars : GoMap GoString GoString) :
    ⦃ True ⦄ extractVarValue src vars
    ⦃ fun r => r.1.data.toList = V ∧ r.2.1.data.toList = [10] ∧ r.2.2 = none ⦄ := by
  unfold extractVarValue
  simp only []
  simp only [plain_swap V.length, inv_swap (β := GoString × Option (GoString × Slice UInt8 × Option Err) × Int64) _ _ _ _
    (fun _ => QuoteInv src)]
  vcgen [h.lineEnd, quote_plain h, trimLine_id, expandVariables_plain, expandEscapes_never, isSpace_exact, isCharFunc,
    indexOf_weak, -Std.bytesIndexFunc_spec, -Std.stringsTrimFunc_spec, -Std.stringsTrimFunc_exact_spec]
  all_goals have hz := h.size
  all_goals have h0 := h.zero
  all_goals have hs := h.small
  all_goals simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure,
    Lean.Order.CompleteLattice.ofProp_prop_eq, PlainInv, Slice.toInt_len, Slice.size,
    Go2Lean.natCast_eq_cast, i0, i1, im1, n0, eq_neg_one, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, ge_iff_le, gt_iff_lt] at *
  all_goals try omega
  all_goals try
    rename ¬ (!_) = true => hq
    rename _ = false => hb
    exact absurd (by rw [hb]; rfl) hq
  all_goals have hd := h.head ‹_› ‹_›
  all_goals have hl := h.line hd
  all_goals try exact absurd (len_zero' ‹_›) (by omega)
  all_goals try exact h.tail ‹_› ‹_›
  all_goals try omega
  case vc46 =>
    rw [← hl.1]
    exact ⟨rfl, (back_init _).2⟩
  all_goals try
    have hv := h.back hd (And.left ‹_ = _ ∧ -1 ≤ _ ∧ _›) ‹_› ‹_›
    have hf := h.str hv
  all_goals try exact hf.1
  all_goals try exact hf.2.1.1
  all_goals try exact hf.2.1.2
  all_goals try exact hf.2.2.1.1
  all_goals try exact hf.2.2.1.2
  all_goals try exact (hf.2.2.2 _ ‹_›).1
  all_goals try exact (hf.2.2.2 _ ‹_›).2
  all_goals try exact hv
  all_goals try exact absurd (And.left ‹_ = (35 : Int32) ∧ _›) (hl.2 _ (by omega))
  all_goals rw [pred' (by omega)]
  all_goals omega

/-! ### The map -/

theorem start_both {K V : List UInt8} (s : Slice UInt8) :
    ⦃ True ⦄ getStatementStart s
    ⦃ fun r => (Line K V s → r = s) ∧ (s.data.toList = [10] → r.data.size = 0) ⦄ := by
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, _⟩ := GoM.ok_of_triple (getStatementStart_weak s) trivial
  refine ⟨r, hr, fun h => ?_, fun h => ?_⟩
  · have f := name_facts _ (h.at_key h.zero)
    obtain ⟨r', hr', e⟩ := GoM.ok_of_triple (start_id (by have := h.size; omega) f.1 f.2.2.2.2.2.1 f.2.1) trivial
    exact Except.ok.inj (hr.symm.trans hr') ▸ e
  · obtain ⟨r', hr', e⟩ := GoM.ok_of_triple start_newline trivial
    rw [show s = newline from slice_ext h] at hr
    exact Except.ok.inj (hr.symm.trans hr') ▸ e

theorem key_both {K V : List UInt8} (s : Slice UInt8) :
    ⦃ True ⦄ locateKeyName s
    ⦃ fun r => (Line K V s → r.1.data.toList = K ∧ r.2.1.data.toList = V ++ [10] ∧ r.2.2 = none) ∧
      (s.data.size = 0 → r.2.2 ≠ none) ⦄ := by
  apply Std.triple_of
  intro _
  obtain ⟨r, hr, hp⟩ := GoM.ok_of_triple (locateKeyName_spec s) trivial
  refine ⟨r, hr, fun h => ?_, fun h e => ?_⟩
  · obtain ⟨r', hr', e⟩ := GoM.ok_of_triple (locateKeyName_line h) trivial
    exact Except.ok.inj (hr.symm.trans hr') ▸ e
  · have h : s.size = 0 := h
    rcases hp e with h1 | h1 <;> omega

/-- `m` is the map `{k: v}`. -/
def Only (k v : GoString) (m : GoMap GoString GoString) : Prop :=
  m.live = true ∧ m.size = 1 ∧ ∀ j, m.get? j = if j = k then some v else none

theorem value_both {V : List UInt8} (src : Slice UInt8) (vars : GoMap GoString GoString) :
    ⦃ Value V src ⦄ extractVarValue src vars
    ⦃ fun r => r.1.data.toList = V ∧ r.2.1.data.toList = [10] ∧ r.2.2 = none ⦄ :=
  Std.triple_of fun h => GoM.ok_of_triple (extractVarValue_line h vars) trivial

/-- The loop over the statements of a line: before the line, after it, at the end. -/
def LineInv (k v : GoString) (src : Slice UInt8) (done : Bool)
    (q : GoMap GoString GoString × Option (Option Err × GoMap GoString GoString) × Slice UInt8) : Prop :=
  (done = false ∧ q.2.1 = none ∧ q.1 = GoMap.make ∧ q.2.2 = src) ∨
  (done = false ∧ q.2.1 = none ∧ Only k v q.1 ∧ q.2.2.data.toList = [10]) ∨
  (done = true ∧ Only k v q.1 ∧ ∀ e, q.2.1 = some e → Only k v e.2)

theorem LineInv.start {k v : GoString} {src a c : Slice UInt8} {m : GoMap GoString GoString}
    {r : Option (Option Err × GoMap GoString GoString)} (h : Line k.data.toList v.data.toList src)
    (hi : LineInv k v src false (m, r, c))
    (hs : (Line k.data.toList v.data.toList c → a = c) ∧ (c.data.toList = [10] → a.data.size = 0)) :
    r = none ∧ ((m = GoMap.make ∧ a = src ∧ c = src) ∨ (Only k v m ∧ a.data.size = 0)) := by
  rcases hi with ⟨_, r0, m0, c0⟩ | ⟨_, r0, m0, c0⟩ | ⟨hn, _⟩
  · have c0 : c = src := c0
    subst c0
    exact ⟨r0, .inl ⟨m0, hs.1 h, rfl⟩⟩
  · exact ⟨r0, .inr ⟨m0, hs.2 c0⟩⟩
  · cases hn

theorem no_key {P : Prop} {n : Nat} {b : Option Err} (hk : P ∧ (n = 0 → ¬ b = none)) (h0 : n = 0) (hb : b = none) : False :=
  hk.2 h0 hb

theorem Line.has_key {K V : List UInt8} {src : Slice UInt8} (h : Line K V src) {P : Prop} {n : Nat} {b : Option Err}
    (hk : (Line K V src → P) ∧ (n = 0 → ¬ b = none)) : P := hk.1 h

theorem Line.no_return {K V : List UInt8} {src : Slice UInt8} (h : Line K V src) : 13 ∉ src.data.toList := by
  rw [h.bytes]
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · exact absurd (h.name _ hm) (by decide)
  · rcases List.mem_cons.mp hm with hm | hm
    · exact absurd hm (by decide)
    · rcases List.mem_append.mp hm with hm | hm
      · exact absurd (h.plain _ hm) (by decide)
      · simp at hm

theorem Line.left {K V : List UInt8} {src l : Slice UInt8} (h : Line K V src) (hl : l.data.toList = V ++ [10]) :
    Value V l := by
  have hz := h.size
  have hs := h.small
  refine ⟨hl, h.value, h.plain, ?_⟩
  have : l.data.size = V.length + 1 := by rw [← Array.length_toList, hl]; simp
  omega

theorem Only.insert {k v k' v' : GoString} {m : GoMap GoString GoString} (hk : k'.data.toList = k.data.toList)
    (hv : v'.data.toList = v.data.toList)
    (h : m.live = true ∧ (∀ j, m.get? j = if j = k' then some v' else GoMap.get? GoMap.make j) ∧
      (GoMap.has (GoMap.make : GoMap GoString GoString) k' = true → m.size = GoMap.size (GoMap.make : GoMap GoString GoString)) ∧
      (GoMap.has (GoMap.make : GoMap GoString GoString) k' = false → m.size = GoMap.size (GoMap.make : GoMap GoString GoString) + 1)) :
    Only k v m := by
  have e := str_ext hk
  have e' := str_ext hv
  subst e e'
  exact ⟨h.1, h.2.2.2 rfl, h.2.1⟩

theorem parseBytes_line {k v : GoString} {src : Slice UInt8} (h : Line k.data.toList v.data.toList src) :
    ⦃ fun _ => True ⦄ parseBytes src GoMap.make ⦃ fun r _ => Only k v r.2 ⦄ := by
  unfold parseBytes
  simp only []
  simp only [parse_swap 0 (β := GoMap GoString GoString × Option (Option Err × GoMap GoString GoString) × Slice UInt8)
    _ _ _ _ (fun d q _ => LineInv k v src d q)]
  vcgen [crlf_id, start_both (K := k.data.toList) (V := v.data.toList), key_both (K := k.data.toList) (V := v.data.toList),
    value_both (V := v.data.toList), -Std.bytesReplace_spec]
  all_goals try simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Assertion.NondetFun.evalsTo_pure, meet_world, ofProp_world, Int.toNat_natCast, Slice.size,
    Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at *
  all_goals try exact .inl ⟨rfl, rfl, rfl, rfl⟩
  all_goals try exact h.small
  case vc2 hi _ _ he => rcases hi with ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨_, _, hi⟩ <;> first | cases hn | exact hi _ he
  case vc3 hi _ => rcases hi with ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨_, hi, _⟩ <;> first | cases hn | exact hi
  all_goals try exact h.no_return
  all_goals have hz := h.size
  all_goals obtain ⟨r0, ⟨m0, a0, c0⟩ | ⟨m0, a0⟩⟩ := LineInv.start h (And.right ‹_ = _ ∧ LineInv _ _ _ false _›) ‹_›
  all_goals try subst a0 c0 m0
  case vc4.inr => exact .inr (.inr ⟨rfl, m0, fun e he => absurd (r0.symm.trans he) (by simp)⟩)
  case vc5.inr => exact .inr (.inr ⟨rfl, m0, by rintro _ ⟨⟩; exact m0⟩)
  all_goals try exact (no_key ‹_ ∧ (_ = 0 → ¬ _ = none)› a0 ‹_›).elim
  case vc4.inl => exact absurd (‹_ = true → _ = 0› ‹_›) (by omega)
  all_goals have hk := h.has_key ‹_ ∧ (_ = 0 → ¬ _ = none)›
  case vc5.inl => exact absurd hk.2.2 ‹_›
  case vc6.inl => exact h.left hk.2.1
  all_goals try rename _ = _ ∧ _ = [(10 : UInt8)] ∧ _ => hv
  case vc7.inl => exact absurd hv.2.2 ‹¬ _ = none›
  case vc8.inl => rfl
  case vc9.inl => exact .inr (by decide)
  case vc10.inl =>
    have hn := congrArg List.length hv.2.1
    simp only [Array.length_toList, List.length_cons, List.length_nil] at hn
    have := And.left ‹_ = _ ∧ LineInv _ _ _ false _›
    omega
  case vc11.inl => exact .inr (.inl ⟨rfl, r0, Only.insert hk.1 hv.1 ‹_›, hv.2.1⟩)

theorem parseBytes_make {k v : GoString} {src : Slice UInt8} (h : Line k.data.toList v.data.toList src)
    (out : GoMap GoString GoString) :
    ⦃ fun _ => out = GoMap.make ⦄ parseBytes src out ⦃ fun r _ => Only k v r.2 ⦄ := by
  by_cases e : out = GoMap.make
  · subst e
    have := parseBytes_line h
    simpa using this
  · exact ⟨fun _ h => absurd h e⟩

theorem UnmarshalBytes_only {k v : GoString} {src : Slice UInt8} (h : Line k.data.toList v.data.toList src) :
    ⦃ fun _ => True ⦄ UnmarshalBytes src ⦃ fun r _ => Only k v r.1 ⦄ := by
  vcgen [UnmarshalBytes, parseBytes_make h]
  all_goals first | rfl | assumption

/-- **Headline 2.** For a simple name `k` and a simple value `v`, the line `k=v`
gives a map with the one key `k`, whose value is `v`. The theorem says nothing
about the error that comes with the map. -/
theorem UnmarshalBytes_line (k v : GoString) (src : Slice UInt8) (hk : k.data.toList ≠ [])
    (hk' : ∀ b ∈ k.data.toList, nameByte b = true) (hv : v.data.toList ≠ [])
    (hv' : ∀ b ∈ v.data.toList, valueByte b = true) (hs : src.data.size ≤ 2 ^ 60)
    (h : src.data.toList = k.data.toList ++ 61 :: (v.data.toList ++ [10])) (w : World) :
    ∃ m e, (UnmarshalBytes src).run' w = .ok (m, e) ∧ m.size = 1 ∧ ∀ j, m.get? j = if j = k then some v else none := by
  obtain ⟨r, hr, _, h1, h2⟩ := GoIO.ok_of_triple (UnmarshalBytes_only ⟨h, hk, hk', hv, hv', hs⟩) trivial w
  exact ⟨r.1, r.2, hr, h1, h2⟩

/-- Headline 2 for the line `A=b`: its conditions can be true. -/
example (w : World) : ∃ m e, (UnmarshalBytes ⟨#[65, 61, 98, 10], by decide⟩).run' w = .ok (m, e) ∧ m.size = 1 ∧
    ∀ j, m.get? j = if j = ⟨#[65], by decide⟩ then some ⟨#[98], by decide⟩ else none :=
  UnmarshalBytes_line ⟨#[65], by decide⟩ ⟨#[98], by decide⟩ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) w

/-! ## The contracts -/

theorem calm_at {a : Array UInt8} (h : ∀ i : Int, 0 ≤ i ∧ i < (a.size : Int) →
    (((a[i.toNat]!).toNat : Int) ≠ 36) ∧ (((a[i.toNat]!).toNat : Int) ≠ 92)) : Calm a.toList := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [Array.length_toList] at hk
  have := h k ⟨by omega, by omega⟩
  simp only [Int.toNat_natCast, getElem!_def, Array.getElem?_eq_getElem hk] at this
  rw [Array.getElem_toList]
  omega

theorem not_at {a : Array UInt8} {n : Nat} (h : ∀ i : Int, 0 ≤ i ∧ i < (a.size : Int) →
    ((a[i.toNat]!).toNat : Int) ≠ n) : ∀ x ∈ a.toList, x.toNat ≠ n := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [Array.length_toList] at hk
  have := h k ⟨by omega, by omega⟩
  simp only [Int.toNat_natCast, getElem!_def, Array.getElem?_eq_getElem hk] at this
  rw [Array.getElem_toList]
  omega

theorem calm_triple {α : Type} {x : GoM α} {P P' : Prop} {Q : α → Prop} {l : List UInt8}
    (h : ⦃ P' ⦄ x ⦃ Q; Stop l ⦄) (hp : P → P' ∧ Calm l) : ⦃ P ⦄ x ⦃ Q ⦄ := by
  apply Std.triple_of
  intro h0
  have h1 := h.le_wp (hp h0).1
  cases x with
  | ok a => exact ⟨a, rfl, h1⟩
  | error e => exact absurd (hp h0).2 h1.2

theorem calm_tripleIO {α : Type} {x : GoIO α} {P P' : Prop} {Q : α → Prop} {l : List UInt8}
    (h : ⦃ fun _ => P' ⦄ x ⦃ fun r _ => Q r; Stop l ⦄) (hp : P → P' ∧ Calm l) :
    ⦃ fun _ => P ⦄ x ⦃ fun r _ => Q r ⦄ := by
  constructor
  intro w h0
  have h1 := h.le_wp w (hp h0).1
  rw [StateT.wp_apply_eq] at h1 ⊢
  revert h1
  cases x.run w with
  | ok a => exact fun h1 => h1
  | error e => exact fun h1 => absurd (hp h0).2 h1.2

theorem indexOfNonSpaceChar.correct : indexOfNonSpaceChar.spec := indexOfNonSpaceChar_spec
go_spec indexOfNonSpaceChar.correct

theorem isCharFunc.correct : isCharFunc.spec := by
  intro char
  go_verify [isCharFunc]
go_spec isCharFunc.correct

theorem getStatementStart.correct : getStatementStart.spec := fun src =>
  Std.triple_of fun h => by
    obtain ⟨r, hr, hw⟩ := GoM.ok_of_triple (getStatementStart_weak src) h
    exact ⟨r, hr, Int.ofNat_le.mpr hw.1⟩
go_spec getStatementStart.correct

theorem isSpace.correct : isSpace.spec := by
  intro r
  go_verify [isSpace]
go_spec isSpace.correct

theorem locateKeyName.correct : locateKeyName.spec := fun src =>
  Std.triple_of fun h => by
    obtain ⟨r, hr, _⟩ := GoM.ok_of_triple (locateKeyName_facts src) h
    exact ⟨r, hr, trivial⟩
go_spec locateKeyName.correct

theorem hasQuotePrefix.correct : hasQuotePrefix.spec := by
  intro src
  go_verify [hasQuotePrefix]
go_spec hasQuotePrefix.correct

theorem isLineEnd.correct : isLineEnd.spec := by
  intro r
  go_verify [isLineEnd]
go_spec isLineEnd.correct

theorem expandVariables.correct : expandVariables.spec := fun v m =>
  Std.triple_of fun h => ⟨v, expandVariables_id v m (not_at h), rfl⟩
go_spec expandVariables.correct

theorem expandEscapes.correct : expandEscapes.spec := fun s =>
  Std.triple_of fun h => ⟨s, expandEscapes_id s (not_at h), rfl⟩
go_spec expandEscapes.correct

theorem extractVarValue.correct : extractVarValue.spec := fun src vars =>
  Std.triple_of fun h => by
    obtain ⟨r, hr, _⟩ := GoM.ok_of_triple (calm_triple (extractVarValue_spec src vars) (P := _)
      fun h => ⟨Int.ofNat_le.mp h.1, calm_at h.2⟩) h
    exact ⟨r, hr, trivial⟩
go_spec extractVarValue.correct

theorem parseBytes.correct : parseBytes.spec := fun src out =>
  calm_tripleIO (parseBytes_spec src out)
    fun h => ⟨⟨Int.ofNat_le.mp h.2.1, h.1.1, Int.ofNat_le.mp h.1.2⟩, calm_at h.2.2⟩
go_spec parseBytes.correct

theorem UnmarshalBytes.correct : UnmarshalBytes.spec := fun src =>
  calm_tripleIO (UnmarshalBytes_spec src) fun h => ⟨Int.ofNat_le.mp h.1, calm_at h.2⟩
go_spec UnmarshalBytes.correct

theorem filenamesOrDefault.correct : filenamesOrDefault.spec := by
  intro filenames
  go_verify [filenamesOrDefault]
go_spec filenamesOrDefault.correct

theorem Unmarshal.correct : Unmarshal.spec := fun str =>
  calm_tripleIO (Unmarshal_spec str) fun h => ⟨Int.ofNat_le.mp h.1, calm_at h.2⟩
go_spec Unmarshal.correct

end godotenv
