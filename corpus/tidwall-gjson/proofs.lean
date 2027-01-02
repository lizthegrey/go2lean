/-
Proofs of the contracts of package gjson, and the headline theorems of the
corpus entry (corpus/tidwall-gjson/README.md).

The order: the grammar of RFC 8259 (`JSON.Text`), a parser on lists that has
the shape of the Go code, the proof that it accepts only and all the texts of
the grammar, and the proof that the Go functions do what the parser does.
-/
import gjson_gen

open Go2Lean Std.WP
set_option linter.unusedVariables false

namespace gjson
namespace JSON
/-! ## JSON texts, from RFC 8259

These definitions say what a JSON text is, with no use of the Go code. A reader
must compare them with sections 2 to 7 of https://www.rfc-editor.org/rfc/rfc8259.
A text is a list of bytes. A byte from 128 on can be in a string, as in
`encoding/json.Valid`: the definitions do not ask that a string is valid UTF-8. -/


/-- Section 2: `ws = *( %x20 / %x09 / %x0A / %x0D )`. -/
def wsByte (b : UInt8) : Bool := b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

def WS (w : List UInt8) : Prop := ∀ b ∈ w, wsByte b = true

def digit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- `DIGIT`, one time or more. -/
def Digits (d : List UInt8) : Prop := d ≠ [] ∧ ∀ b ∈ d, digit b = true

/-- Section 6: `int = zero / ( digit1-9 *DIGIT )`. -/
def Int' (n : List UInt8) : Prop := n = [0x30] ∨ (Digits n ∧ n.head? ≠ some 0x30)

/-- `frac = decimal-point 1*DIGIT`, or nothing. -/
def Frac (f : List UInt8) : Prop := f = [] ∨ ∃ d, Digits d ∧ f = 0x2E :: d

/-- `exp = e [ minus / plus ] 1*DIGIT`, or nothing. -/
def Exp (x : List UInt8) : Prop :=
  x = [] ∨ ∃ e s d, (e = 0x65 ∨ e = 0x45) ∧ (s = [] ∨ s = [0x2B] ∨ s = [0x2D]) ∧ Digits d ∧ x = e :: (s ++ d)

/-- `number = [ minus ] int [ frac ] [ exp ]`. -/
def Number (n : List UInt8) : Prop :=
  ∃ m i f x, (m = [] ∨ m = [0x2D]) ∧ Int' i ∧ Frac f ∧ Exp x ∧ n = m ++ (i ++ (f ++ x))

def hex (b : UInt8) : Bool := digit b || (0x61 ≤ b && b ≤ 0x66) || (0x41 ≤ b && b ≤ 0x46)

/-- Section 7: the bytes after a `\` that are an escape alone. -/
def escByte (b : UInt8) : Bool :=
  b == 0x22 || b == 0x5C || b == 0x2F || b == 0x62 || b == 0x66 || b == 0x6E || b == 0x72 || b == 0x74

/-- `*char`: what is between the quotes of a string. -/
inductive Chars : List UInt8 → Prop
  | nil : Chars []
  | plain {b l} : 0x20 ≤ b → b ≠ 0x22 → b ≠ 0x5C → Chars l → Chars (b :: l)
  | esc {b l} : escByte b = true → Chars l → Chars (0x5C :: b :: l)
  | uni {a b c d l} : hex a = true → hex b = true → hex c = true → hex d = true → Chars l →
      Chars (0x5C :: 0x75 :: a :: b :: c :: d :: l)

/-- `string = quotation-mark *char quotation-mark`. -/
def Str (s : List UInt8) : Prop := ∃ c, Chars c ∧ s = 0x22 :: (c ++ [0x22])

mutual
/-- Section 3: a value. -/
inductive Value : List UInt8 → Prop
  | null : Value [0x6E, 0x75, 0x6C, 0x6C]
  | true : Value [0x74, 0x72, 0x75, 0x65]
  | false : Value [0x66, 0x61, 0x6C, 0x73, 0x65]
  | number {n} : Number n → Value n
  | string {s} : Str s → Value s
  | emptyArray {w} : WS w → Value (0x5B :: (w ++ [0x5D]))
  | array {e} : Elements e → Value (0x5B :: (e ++ [0x5D]))
  | emptyObject {w} : WS w → Value (0x7B :: (w ++ [0x7D]))
  | object {m} : Members m → Value (0x7B :: (m ++ [0x7D]))

/-- Section 5: `value *( value-separator value )`, with white space. -/
inductive Elements : List UInt8 → Prop
  | one {w v w'} : WS w → Value v → WS w' → Elements (w ++ (v ++ w'))
  | more {w v w' e} : WS w → Value v → WS w' → Elements e → Elements (w ++ (v ++ (w' ++ 0x2C :: e)))

/-- Section 4: `member *( value-separator member )`, with white space. -/
inductive Members : List UInt8 → Prop
  | one {w k w1 w2 v w3} : WS w → Str k → WS w1 → WS w2 → Value v → WS w3 →
      Members (w ++ (k ++ (w1 ++ 0x3A :: (w2 ++ (v ++ w3)))))
  | more {w k w1 w2 v w3 m} : WS w → Str k → WS w1 → WS w2 → Value v → WS w3 → Members m →
      Members (w ++ (k ++ (w1 ++ 0x3A :: (w2 ++ (v ++ (w3 ++ 0x2C :: m))))))
end

/-- Section 2: `JSON-text = ws value ws`. -/
def Text (t : List UInt8) : Prop := ∃ w v w', WS w ∧ Value v ∧ WS w' ∧ t = w ++ (v ++ w')


/-! ## A parser of the grammar

`parse` functions give what is left after a part of the text, or `none`. They
have the steps of the Go code, so a proof about the Go code needs no grammar. -/


def skip : List UInt8 → List UInt8
  | [] => []
  | b :: l => if wsByte b then skip l else b :: l

def digits : List UInt8 → List UInt8
  | [] => []
  | b :: l => if digit b then digits l else b :: l

/-- One digit or more. -/
def digits1 : List UInt8 → Option (List UInt8)
  | b :: l => if digit b then some (digits l) else none
  | [] => none

def pInt : List UInt8 → Option (List UInt8)
  | b :: l => if b = 0x30 then some l else digits1 (b :: l)
  | [] => none

def pFrac : List UInt8 → Option (List UInt8)
  | b :: l => if b = 0x2E then digits1 l else some (b :: l)
  | [] => some []

def pSign : List UInt8 → List UInt8
  | b :: l => if b = 0x2B ∨ b = 0x2D then l else b :: l
  | [] => []

def pExp : List UInt8 → Option (List UInt8)
  | b :: l => if b = 0x65 ∨ b = 0x45 then digits1 (pSign l) else some (b :: l)
  | [] => some []

def pNumber : List UInt8 → Option (List UInt8)
  | b :: l => do pExp (← pFrac (← pInt (if b = 0x2D then l else b :: l)))
  | [] => none

/-- A string after its first quote. -/
def pChars : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: l =>
    if b < 0x20 then none
    else if b = 0x5C then
      match l with
      | [] => none
      | c :: l =>
        if escByte c then pChars l
        else if c = 0x75 then
          match l with
          | a :: b :: c :: d :: l => if hex a && hex b && hex c && hex d then pChars l else none
          | _ => none
        else none
    else if b = 0x22 then some l
    else pChars l

def byte (c : UInt8) : List UInt8 → Option (List UInt8)
  | b :: l => if b = c then some l else none
  | [] => none

mutual
/-- White space, and a value. -/
def pValue : Nat → List UInt8 → Option (List UInt8)
  | 0, _ => none
  | n + 1, l =>
    match skip l with
    | [] => none
    | b :: t =>
      if b = 0x7B then
        match skip t with
        | c :: t' => if c = 0x7D then some t' else pMembers n (c :: t')
        | [] => none
      else if b = 0x5B then
        match skip t with
        | c :: t' => if c = 0x5D then some t' else pElements n (c :: t')
        | [] => none
      else if b = 0x22 then pChars t
      else if b = 0x2D ∨ digit b then pNumber (b :: t)
      else if b = 0x74 then (byte 0x72 t).bind fun t => (byte 0x75 t).bind (byte 0x65)
      else if b = 0x66 then (byte 0x61 t).bind fun t => (byte 0x6C t).bind fun t => (byte 0x73 t).bind (byte 0x65)
      else if b = 0x6E then (byte 0x75 t).bind fun t => (byte 0x6C t).bind (byte 0x6C)
      else none

def pElements : Nat → List UInt8 → Option (List UInt8)
  | 0, _ => none
  | n + 1, l =>
    match pValue n l with
    | none => none
    | some r =>
      match skip r with
      | c :: r => if c = 0x5D then some r else if c = 0x2C then pElements n r else none
      | [] => none

def pMembers : Nat → List UInt8 → Option (List UInt8)
  | 0, _ => none
  | n + 1, l =>
    match (byte 0x22 (skip l)).bind pChars with
    | none => none
    | some r =>
      match (byte 0x3A (skip r)).bind (pValue n) with
      | none => none
      | some r =>
        match skip r with
        | c :: r => if c = 0x7D then some r else if c = 0x2C then pMembers n r else none
        | [] => none
end

def parse (l : List UInt8) : Bool :=
  match pValue (2 * l.length + 2) l with
  | some r => (skip r).isEmpty
  | none => false

/-! ### The parser accepts only texts of the grammar -/

theorem skip_eq (l : List UInt8) : ∃ w, WS w ∧ l = w ++ skip l := by
  induction l with
  | nil => exact ⟨[], by simp [WS], rfl⟩
  | cons b l ih =>
    by_cases h : wsByte b = true
    · obtain ⟨w, h1, h2⟩ := ih
      refine ⟨b :: w, ?_, ?_⟩
      · intro x hx; exact (List.mem_cons.mp hx).elim (fun e => e ▸ h) (h1 x)
      · simp only [skip, h, ite_true, List.cons_append, ← h2]
    · exact ⟨[], by simp [WS], by simp [skip, h]⟩

theorem digits_eq (l : List UInt8) : ∃ d, (∀ b ∈ d, digit b = true) ∧ l = d ++ digits l := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons b l ih =>
    by_cases h : digit b = true
    · obtain ⟨w, h1, h2⟩ := ih
      refine ⟨b :: w, ?_, ?_⟩
      · intro x hx; exact (List.mem_cons.mp hx).elim (fun e => e ▸ h) (h1 x)
      · simp only [digits, h, ite_true, List.cons_append, ← h2]
    · exact ⟨[], by simp, by simp [digits, h]⟩

theorem digits1_eq {l r : List UInt8} (h : digits1 l = some r) :
    ∃ d, Digits d ∧ l = d ++ r ∧ d.head? = l.head? := by
  cases l with
  | nil => cases h
  | cons b l =>
    rw [digits1] at h
    split at h
    · rename_i hb
      cases h
      obtain ⟨d, h1, h2⟩ := digits_eq l
      refine ⟨b :: d, ⟨by simp, ?_⟩, by rw [List.cons_append, ← h2], rfl⟩
      intro x hx; exact (List.mem_cons.mp hx).elim (fun e => e ▸ hb) (h1 x)
    · cases h

theorem pInt_eq {l r : List UInt8} (h : pInt l = some r) : ∃ i, Int' i ∧ l = i ++ r := by
  cases l with
  | nil => cases h
  | cons b l =>
    rw [pInt] at h
    split at h
    · rename_i hb; cases h; exact ⟨[0x30], .inl rfl, by rw [hb]; rfl⟩
    · rename_i hb
      obtain ⟨d, h1, h2, h3⟩ := digits1_eq h
      exact ⟨d, .inr ⟨h1, by rw [h3]; simpa using hb⟩, h2⟩

theorem pFrac_eq {l r : List UInt8} (h : pFrac l = some r) : ∃ f, Frac f ∧ l = f ++ r := by
  cases l with
  | nil => cases h; exact ⟨[], .inl rfl, rfl⟩
  | cons b l =>
    rw [pFrac] at h
    split at h
    · rename_i hb
      obtain ⟨d, h1, h2, _⟩ := digits1_eq h
      exact ⟨0x2E :: d, .inr ⟨d, h1, rfl⟩, by rw [hb, h2]; rfl⟩
    · cases h; exact ⟨[], .inl rfl, rfl⟩

theorem pSign_eq (l : List UInt8) : ∃ s, (s = [] ∨ s = [0x2B] ∨ s = [0x2D]) ∧ l = s ++ pSign l := by
  cases l with
  | nil => exact ⟨[], .inl rfl, rfl⟩
  | cons b l =>
    rw [pSign]
    split
    · rename_i hb
      rcases hb with rfl | rfl
      · exact ⟨[0x2B], .inr (.inl rfl), rfl⟩
      · exact ⟨[0x2D], .inr (.inr rfl), rfl⟩
    · exact ⟨[], .inl rfl, rfl⟩

theorem pExp_eq {l r : List UInt8} (h : pExp l = some r) : ∃ x, Exp x ∧ l = x ++ r := by
  cases l with
  | nil => cases h; exact ⟨[], .inl rfl, rfl⟩
  | cons b l =>
    rw [pExp] at h
    split at h
    · rename_i hb
      obtain ⟨d, h1, h2, _⟩ := digits1_eq h
      obtain ⟨s, h3, h4⟩ := pSign_eq l
      exact ⟨b :: (s ++ d), .inr ⟨b, s, d, hb, h3, h1, rfl⟩, by rw [h4, h2]; simp⟩
    · cases h; exact ⟨[], .inl rfl, rfl⟩

theorem pNumber_eq {l r : List UInt8} (h : pNumber l = some r) : ∃ n, Number n ∧ l = n ++ r := by
  cases l with
  | nil => cases h
  | cons b l =>
    simp only [pNumber, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨l1, h1, l2, h2, h3⟩ := h
    obtain ⟨i, hi, e1⟩ := pInt_eq h1
    obtain ⟨f, hf, e2⟩ := pFrac_eq h2
    obtain ⟨x, hx, e3⟩ := pExp_eq h3
    by_cases hb : b = 0x2D
    · rw [ite_eq_left hb] at e1
      exact ⟨[0x2D] ++ (i ++ (f ++ x)), ⟨_, i, f, x, .inr rfl, hi, hf, hx, rfl⟩, by rw [hb, e1, e2, e3]; simp⟩
    · rw [ite_eq_right hb] at e1
      exact ⟨[] ++ (i ++ (f ++ x)), ⟨_, i, f, x, .inl rfl, hi, hf, hx, rfl⟩, by rw [e1, e2, e3]; simp⟩

theorem pChars_eq : ∀ {l r : List UInt8}, pChars l = some r → ∃ c, Chars c ∧ l = c ++ 0x22 :: r := by
  intro l
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    intro r h
    cases l with
    | nil => simp [pChars] at h
    | cons b l =>
      rw [pChars.eq_def] at h
      dsimp only at h
      split at h
      · cases h
      rename_i h1
      split at h
      · rename_i h2
        split at h
        · cases h
        rename_i c l
        split at h
        · rename_i h3
          obtain ⟨c', h4, h5⟩ := ih _ (by simp at hn; omega) rfl h
          exact ⟨_, .esc h3 h4, by rw [h2, h5]; rfl⟩
        split at h
        · rename_i h3
          split at h
          · rename_i a b c d l
            split at h
            · rename_i h4
              simp only [Bool.and_eq_true] at h4
              obtain ⟨c', h5, h6⟩ := ih _ (by simp at hn; omega) rfl h
              exact ⟨_, .uni h4.1.1.1 h4.1.1.2 h4.1.2 h4.2 h5, by rw [h2, h3, h6]; rfl⟩
            · cases h
          · cases h
        · cases h
      · rename_i h2
        split at h
        · rename_i h3; cases h; exact ⟨[], .nil, by rw [h3]; rfl⟩
        · rename_i h3
          obtain ⟨c', h4, h5⟩ := ih _ (by simp at hn; omega) rfl h
          exact ⟨_, .plain (UInt8.not_lt.mp h1) h3 h2 h4, by rw [h5]; rfl⟩

theorem byte_eq {c : UInt8} {l r : List UInt8} (h : byte c l = some r) : l = c :: r := by
  cases l with
  | nil => cases h
  | cons b l =>
    rw [byte] at h
    split at h
    · rename_i hb; cases h; rw [hb]
    · cases h



theorem ws_nil : WS [] := by simp [WS]

theorem ws_app {a b : List UInt8} (ha : WS a) (hb : WS b) : WS (a ++ b) := fun x hx =>
  (List.mem_append.mp hx).elim (ha x) (hb x)

/-- What the three parsers give is a rest of the text, after a part of the grammar. -/
theorem parse_sound (n : Nat) :
    (∀ l r, pValue n l = some r → ∃ w v, WS w ∧ Value v ∧ l = w ++ (v ++ r)) ∧
    (∀ l r, pElements n l = some r → ∃ e, Elements e ∧ l = e ++ 0x5D :: r) ∧
    (∀ l r, pMembers n l = some r → ∃ m, Members m ∧ l = m ++ 0x7D :: r) := by
  induction n with
  | zero => exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | succ n ih =>
    obtain ⟨iv, ie, im⟩ := ih
    refine ⟨fun l r h => ?_, fun l r h => ?_, fun l r h => ?_⟩
    · rw [pValue] at h
      obtain ⟨w, hw, e⟩ := skip_eq l
      split at h
      · cases h
      rename_i b t hs
      rw [hs] at e
      refine ⟨w, ?_⟩
      suffices ∃ v, Value v ∧ b :: t = v ++ r by
        obtain ⟨v, h1, h2⟩ := this
        exact ⟨v, hw, h1, by rw [e, h2]⟩
      obtain ⟨w1, hw1, e1⟩ := skip_eq t
      split at h
      · rename_i hb
        subst hb
        split at h
        · rename_i c t' hs1
          rw [hs1] at e1
          split at h
          · rename_i hc; subst hc; cases h
            exact ⟨_, .emptyObject hw1, by rw [e1]; simp⟩
          · obtain ⟨m, h1, h2⟩ := im _ _ h
            rw [h2] at e1
            have hm : Members (w1 ++ m) := by
              cases h1 with
              | one a b c d e f => rw [← List.append_assoc]; exact .one (ws_app hw1 a) b c d e f
              | more a b c d e f g => rw [← List.append_assoc]; exact .more (ws_app hw1 a) b c d e f g
            exact ⟨_, .object hm, by rw [e1]; simp⟩
        · cases h
      split at h
      · rename_i hb
        subst hb
        split at h
        · rename_i c t' hs1
          rw [hs1] at e1
          split at h
          · rename_i hc; subst hc; cases h
            exact ⟨_, .emptyArray hw1, by rw [e1]; simp⟩
          · obtain ⟨m, h1, h2⟩ := ie _ _ h
            rw [h2] at e1
            have hm : Elements (w1 ++ m) := by
              cases h1 with
              | one a b c => rw [← List.append_assoc]; exact .one (ws_app hw1 a) b c
              | more a b c d => rw [← List.append_assoc]; exact .more (ws_app hw1 a) b c d
            exact ⟨_, .array hm, by rw [e1]; simp⟩
        · cases h
      split at h
      · rename_i hb
        obtain ⟨c, h1, h2⟩ := pChars_eq h
        exact ⟨_, .string ⟨c, h1, rfl⟩, by rw [hb, h2]; simp⟩
      split at h
      · obtain ⟨m, h1, h2⟩ := pNumber_eq h
        exact ⟨_, .number h1, h2⟩
      split at h
      · rename_i hb
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨a, h1, c, h2, h3⟩ := h
        exact ⟨_, .true, by rw [hb, byte_eq h1, byte_eq h2, byte_eq h3]; rfl⟩
      split at h
      · rename_i hb
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨a, h1, c, h2, d, h3, h4⟩ := h
        exact ⟨_, .false, by rw [hb, byte_eq h1, byte_eq h2, byte_eq h3, byte_eq h4]; rfl⟩
      split at h
      · rename_i hb
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨a, h1, c, h2, h3⟩ := h
        exact ⟨_, .null, by rw [hb, byte_eq h1, byte_eq h2, byte_eq h3]; rfl⟩
      · cases h
    · rw [pElements] at h
      split at h
      · cases h
      rename_i r1 h1
      obtain ⟨w, v, hw, hv, e⟩ := iv _ _ h1
      obtain ⟨w1, hw1, e1⟩ := skip_eq r1
      split at h
      · rename_i c r2 hs
        rw [hs] at e1
        split at h
        · rename_i hc; subst hc; cases h
          exact ⟨_, .one hw hv hw1, by rw [e, e1]; simp⟩
        split at h
        · rename_i hc; subst hc
          obtain ⟨m, h3, h4⟩ := ie _ _ h
          exact ⟨_, .more hw hv hw1 h3, by rw [e, e1, h4]; simp⟩
        · cases h
      · cases h
    · rw [pMembers] at h
      split at h
      · cases h
      rename_i r1 h1
      simp only [Option.bind_eq_some_iff] at h1
      obtain ⟨k, hk, h1⟩ := h1
      obtain ⟨w, hw, e⟩ := skip_eq l
      obtain ⟨c, hc, e1⟩ := pChars_eq h1
      rw [byte_eq hk, e1] at e
      split at h
      · cases h
      rename_i r2 h2
      simp only [Option.bind_eq_some_iff] at h2
      obtain ⟨k2, hk2, h2⟩ := h2
      obtain ⟨w1, hw1, e2⟩ := skip_eq r1
      rw [byte_eq hk2] at e2
      obtain ⟨w2, v, hw2, hv, e3⟩ := iv _ _ h2
      obtain ⟨w3, hw3, e4⟩ := skip_eq r2
      split at h
      · rename_i c' r3 hs
        rw [hs] at e4
        split at h
        · rename_i hc'; subst hc'; cases h
          exact ⟨_, .one hw ⟨c, hc, rfl⟩ hw1 hw2 hv hw3, by rw [e, e2, e3, e4]; simp⟩
        split at h
        · rename_i hc'; subst hc'
          obtain ⟨m, h3, h4⟩ := im _ _ h
          exact ⟨_, .more hw ⟨c, hc, rfl⟩ hw1 hw2 hv hw3 h3, by rw [e, e2, e3, e4, h4]; simp⟩
        · cases h
      · cases h

/-! ### The parser accepts each text of the grammar -/

theorem skip_ws {w : List UInt8} (h : WS w) (l : List UInt8) : skip (w ++ l) = skip l := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.cons_append, skip, ite_eq_left (h b (by simp))]
    exact ih fun x hx => h x (by simp [hx])

/-- What can come after a value: nothing, white space, a comma or a closing bracket. -/
def Stop (r : List UInt8) : Prop :=
  ∀ b, r.head? = some b → digit b = false ∧ b ≠ 0x2E ∧ b ≠ 0x65 ∧ b ≠ 0x45

theorem digits_app {d : List UInt8} (h : ∀ b ∈ d, digit b = true) {r : List UInt8}
    (hr : ∀ b, r.head? = some b → digit b = false) : digits (d ++ r) = r := by
  induction d with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => simp [digits, hr b rfl]
  | cons b d ih =>
    rw [List.cons_append, digits, ite_eq_left (h b (by simp))]
    exact ih fun x hx => h x (by simp [hx])

theorem digits1_app {d : List UInt8} (h : Digits d) {r : List UInt8}
    (hr : ∀ b, r.head? = some b → digit b = false) : digits1 (d ++ r) = some r := by
  obtain ⟨h0, h⟩ := h
  cases d with
  | nil => exact absurd rfl h0
  | cons b d =>
    rw [List.cons_append, digits1, ite_eq_left (h b (by simp)), digits_app (fun x hx => h x (by simp [hx])) hr]

theorem digit_facts {b : UInt8} (h : digit b = true) :
    wsByte b = false ∧ b ≠ 0x5D ∧ b ≠ 0x7D ∧ b ≠ 0x2D := by
  have key : ∀ n : Fin 256, digit (UInt8.ofNat n.val) = true → wsByte (UInt8.ofNat n.val) = false ∧
      UInt8.ofNat n.val ≠ 0x5D ∧ UInt8.ofNat n.val ≠ 0x7D ∧ UInt8.ofNat n.val ≠ 0x2D := by decide +kernel
  have := key ⟨b.toNat, b.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at this
  exact this h

theorem pNumber_app {n r : List UInt8} (h : Number n) (hr : Stop r) : pNumber (n ++ r) = some r := by
  obtain ⟨m, i, f, x, hm, hi, hf, hx, rfl⟩ := h
  have hrd : ∀ b, r.head? = some b → digit b = false := fun b hb => (hr b hb).1
  have h3 : pExp (x ++ r) = some r := by
    rcases hx with rfl | ⟨e, s, d, he, hs, hd, rfl⟩
    · cases r with
      | nil => rfl
      | cons b r =>
        have := hr b rfl
        rw [List.nil_append, pExp, ite_eq_right (fun h => h.elim this.2.2.1 this.2.2.2)]
    · rw [List.cons_append, pExp, ite_eq_left he]
      have : pSign (s ++ d ++ r) = d ++ r := by
        rcases hs with rfl | rfl | rfl
        · obtain ⟨h0, hd⟩ := hd
          cases d with
          | nil => exact absurd rfl h0
          | cons b d =>
            have hb := hd b (by simp)
            rw [List.nil_append, List.cons_append, pSign, ite_eq_right]
            rintro (rfl | rfl) <;> exact absurd hb (by decide)
        · rfl
        · rfl
      rw [this]; exact digits1_app hd hrd
  have hxr : ∀ b, (x ++ r).head? = some b → digit b = false ∧ b ≠ 0x2E := by
    intro b hb
    rcases hx with rfl | ⟨e, s, d, he, hs, hd, rfl⟩
    · exact ⟨(hr b hb).1, (hr b hb).2.1⟩
    · simp at hb; subst hb; rcases he with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have h2 : pFrac (f ++ (x ++ r)) = some (x ++ r) := by
    rcases hf with rfl | ⟨d, hd, rfl⟩
    · rw [List.nil_append]
      cases hq : x ++ r with
      | nil => rfl
      | cons b t => rw [pFrac, ite_eq_right (hxr b (by rw [hq]; rfl)).2]
    · rw [List.cons_append, pFrac, ite_eq_left rfl]
      exact digits1_app hd fun b hb => (hxr b hb).1
  have hfr : ∀ b, (f ++ (x ++ r)).head? = some b → digit b = false := by
    intro b hb
    rcases hf with rfl | ⟨d, hd, rfl⟩
    · exact (hxr b hb).1
    · simp at hb; subst hb; decide
  have h1 : pInt (i ++ (f ++ (x ++ r))) = some (f ++ (x ++ r)) ∧ ∃ b t, i = b :: t ∧ b ≠ 0x2D := by
    rcases hi with rfl | ⟨hd, hn⟩
    · exact ⟨rfl, _, _, rfl, by decide⟩
    · cases i with
      | nil => exact absurd rfl hd.1
      | cons b t =>
        have hb : b ≠ 0x30 := by simpa using hn
        refine ⟨?_, b, t, rfl, ?_⟩
        · rw [List.cons_append, pInt, ite_eq_right hb]; exact digits1_app hd hfr
        · exact (digit_facts (hd.2 b (by simp))).2.2.2
  obtain ⟨h1, b, t, rfl, hb⟩ := h1
  simp only [List.append_assoc]
  rcases hm with rfl | rfl
  · rw [List.nil_append, List.cons_append, pNumber, ite_eq_right hb, ← List.cons_append, h1]
    simp [h2, h3]
  · rw [List.cons_append, pNumber, ite_eq_left rfl, List.nil_append, h1]
    simp [h2, h3]

theorem pChars_app {c : List UInt8} (h : Chars c) (r : List UInt8) : pChars (c ++ 0x22 :: r) = some r := by
  induction h with
  | nil => rw [List.nil_append, pChars.eq_def]; simp
  | @plain b l h1 h2 h3 _ ih =>
    rw [List.cons_append, pChars.eq_def]
    dsimp only
    rw [ite_eq_right (UInt8.not_lt.mpr h1), ite_eq_right h3, ite_eq_right h2]; exact ih
  | @esc b l h1 _ ih =>
    rw [List.cons_append, List.cons_append, pChars.eq_def]
    simp [h1, ih]
  | @uni a b c d l h1 h2 h3 h4 _ ih =>
    simp only [List.cons_append]
    rw [pChars.eq_def]
    simp [h1, h2, h3, h4, ih, show escByte 0x75 = false from rfl]

/-- The first byte of a value. -/
theorem value_head {v : List UInt8} (h : Value v) :
    ∃ b t, v = b :: t ∧ wsByte b = false ∧ b ≠ 0x5D ∧ b ≠ 0x7D := by
  cases h with
  | number h =>
    obtain ⟨m, i, f, x, hm, hi, _, _, rfl⟩ := h
    rcases hm with rfl | rfl
    · rcases hi with rfl | ⟨hd, _⟩
      · exact ⟨_, _, rfl, by decide, by decide, by decide⟩
      · cases i with
        | nil => exact absurd rfl hd.1
        | cons b t =>
          have hb := hd.2 b (by simp)
          have := digit_facts hb
          exact ⟨b, _, rfl, this.1, this.2.1, this.2.2.1⟩
    · exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  | string h => obtain ⟨c, _, rfl⟩ := h; exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  | _ => exact ⟨_, _, rfl, by decide, by decide, by decide⟩

theorem skip_value {w v : List UInt8} (hw : WS w) (hv : Value v) (r : List UInt8) : skip (w ++ (v ++ r)) = v ++ r := by
  obtain ⟨b, t, rfl, h, _⟩ := value_head hv
  rw [skip_ws hw, List.cons_append, skip, ite_eq_right (by simp [h])]


theorem skip_skip (l : List UInt8) : skip (skip l) = skip l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : wsByte b = true
    · simp [skip, h, ih]
    · simp [skip, h]

theorem pValue_skip (n : Nat) (l : List UInt8) : pValue n (skip l) = pValue n l := by
  cases n with
  | zero => rfl
  | succ n => simp only [pValue, skip_skip]

theorem pElements_skip (n : Nat) (l : List UInt8) : pElements n (skip l) = pElements n l := by
  cases n with
  | zero => rfl
  | succ n => simp only [pElements, pValue_skip]

theorem pMembers_skip (n : Nat) (l : List UInt8) : pMembers n (skip l) = pMembers n l := by
  cases n with
  | zero => rfl
  | succ n => simp only [pMembers, skip_skip]

theorem stop_ws {w : List UInt8} (hw : WS w) {r : List UInt8} (hr : Stop r) : Stop (w ++ r) := by
  cases w with
  | nil => exact hr
  | cons b w =>
    intro x hx
    simp at hx; subst hx
    have := hw b (by simp)
    simp only [wsByte, Bool.or_eq_true, beq_iff_eq] at this
    rcases this with ((rfl | rfl) | rfl) | rfl <;> decide

theorem stop_cons {b : UInt8} (r : List UInt8)
    (h : digit b = false ∧ b ≠ 0x2E ∧ b ≠ 0x65 ∧ b ≠ 0x45) : Stop (b :: r) := by
  intro x hx; simp at hx; subst hx; exact h

theorem stop_nil : Stop [] := fun _ h => by cases h

theorem elements_head {e : List UInt8} (h : Elements e) (r : List UInt8) :
    ∃ b t, skip (e ++ r) = b :: t ∧ b ≠ 0x5D := by
  cases h with
  | one hw hv _ =>
    obtain ⟨b, t, rfl, _, h, _⟩ := value_head hv
    exact ⟨b, _, by rw [List.append_assoc, List.append_assoc, skip_value hw hv]; rfl, h⟩
  | more hw hv _ _ =>
    obtain ⟨b, t, rfl, _, h, _⟩ := value_head hv
    exact ⟨b, _, by rw [List.append_assoc, List.append_assoc, skip_value hw hv]; rfl, h⟩

theorem members_head {e : List UInt8} (h : Members e) (r : List UInt8) :
    ∃ t, skip (e ++ r) = 0x22 :: t := by
  cases h with
  | one hw hk =>
    obtain ⟨c, _, rfl⟩ := hk
    exact ⟨_, by rw [List.append_assoc, skip_ws hw]; rfl⟩
  | more hw hk =>
    obtain ⟨c, _, rfl⟩ := hk
    exact ⟨_, by rw [List.append_assoc, skip_ws hw]; rfl⟩

theorem number_head {n : List UInt8} (h : Number n) : ∃ b t, n = b :: t ∧ (b = 0x2D ∨ digit b = true) := by
  obtain ⟨m, i, f, x, hm, hi, _, _, rfl⟩ := h
  rcases hm with rfl | rfl
  · rcases hi with rfl | ⟨hd, _⟩
    · exact ⟨_, _, rfl, .inr (by decide)⟩
    · cases i with
      | nil => exact absurd rfl hd.1
      | cons b t => exact ⟨b, _, rfl, .inr (hd.2 b (by simp))⟩
  · exact ⟨_, _, rfl, .inl rfl⟩

theorem digit_ne {b : UInt8} (h : b = 0x2D ∨ digit b = true) : b ≠ 0x7B ∧ b ≠ 0x5B ∧ b ≠ 0x22 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h (by decide)

theorem key_app {w k w1 : List UInt8} (hw : WS w) (hk : Str k) (hw1 : WS w1) (r : List UInt8) :
    (byte 0x22 (skip (w ++ (k ++ (w1 ++ 0x3A :: r))))).bind pChars = some (w1 ++ 0x3A :: r) ∧
    byte 0x3A (skip (w1 ++ 0x3A :: r)) = some r := by
  obtain ⟨c, hc, rfl⟩ := hk
  refine ⟨?_, ?_⟩
  · rw [skip_ws hw]
    have := pChars_app hc (w1 ++ 0x3A :: r)
    simpa [skip, wsByte, byte] using this
  · rw [skip_ws hw1]; rfl

mutual
theorem pValue_app {v : List UInt8} (h : Value v) :
    ∀ (n : Nat) (w r : List UInt8), 2 * v.length ≤ n → WS w → Stop r → pValue n (w ++ (v ++ r)) = some r := by
  intro n w r hn hw hr
  have hs := skip_value hw h r
  match h with
  | .null | .true | .false =>
    cases n with
    | zero => simp at hn
    | succ n => rw [pValue, hs]; rfl
  | .number hv =>
    obtain ⟨b, t, rfl, hb⟩ := number_head hv
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [pValue, hs]
      have := digit_ne hb
      simp only [List.cons_append, this.1, this.2.1, this.2.2, hb, ite_true, ite_false]
      exact pNumber_app hv hr
  | .string hv =>
    obtain ⟨c, hc, rfl⟩ := hv
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [pValue, hs]
      simpa using pChars_app hc r
  | .emptyArray hv =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [pValue, hs]
      simp [skip_ws hv, skip, wsByte]
  | .emptyObject hv =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [pValue, hs]
      simp [skip_ws hv, skip, wsByte]
  | .array (e := e) hv =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [pValue, hs]
      have ih := pElements_app hv n r (by simp at hn; omega)
      obtain ⟨b, t, h1, h2⟩ := elements_head hv (0x5D :: r)
      rw [← pElements_skip, h1] at ih
      simp [h1, h2, ih]
  | .object (m := e) hv =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [pValue, hs]
      have ih := pMembers_app hv n r (by simp at hn; omega)
      obtain ⟨t, h1⟩ := members_head hv (0x7D :: r)
      rw [← pMembers_skip, h1] at ih
      simp [h1, ih]
theorem pElements_app {e : List UInt8} (h : Elements e) :
    ∀ (n : Nat) (r : List UInt8), 2 * e.length + 1 ≤ n → pElements n (e ++ 0x5D :: r) = some r := by
  intro n r hn
  match h with
  | .one (w := w) (v := v) (w' := w') hw hv hw' =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have ih := pValue_app hv n w (w' ++ 0x5D :: r) (by simp at hn; omega) hw
        (stop_ws hw' (stop_cons r (by decide)))
      simp only [List.append_assoc]
      rw [pElements, ih]
      simp [skip_ws hw', skip, wsByte]
  | .more (w := w) (v := v) (w' := w') (e := e) hw hv hw' he =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have ih := pValue_app hv n w (w' ++ 0x2C :: (e ++ 0x5D :: r)) (by simp at hn; omega) hw
        (stop_ws hw' (stop_cons _ (by decide)))
      have ih2 := pElements_app he n r (by simp at hn; omega)
      simp only [List.append_assoc, List.cons_append]
      rw [pElements, ih]
      simp [skip_ws hw', skip, wsByte, ih2]
theorem pMembers_app {e : List UInt8} (h : Members e) :
    ∀ (n : Nat) (r : List UInt8), 2 * e.length + 1 ≤ n → pMembers n (e ++ 0x7D :: r) = some r := by
  intro n r hn
  match h with
  | .one (w := w) (k := k) (w1 := w1) (w2 := w2) (v := v) (w3 := w3) hw hk hw1 hw2 hv hw3 =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have ih := pValue_app hv n w2 (w3 ++ 0x7D :: r) (by simp at hn; omega) hw2
        (stop_ws hw3 (stop_cons r (by decide)))
      have hk' := key_app hw hk hw1 (w2 ++ (v ++ (w3 ++ 0x7D :: r)))
      simp only [List.append_assoc, List.cons_append]
      rw [pMembers, hk'.1]
      simp only [hk'.2, Option.bind_some, ih]
      simp [skip_ws hw3, skip, wsByte]
  | .more (w := w) (k := k) (w1 := w1) (w2 := w2) (v := v) (w3 := w3) (m := m) hw hk hw1 hw2 hv hw3 hm =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have ih := pValue_app hv n w2 (w3 ++ 0x2C :: (m ++ 0x7D :: r)) (by simp at hn; omega) hw2
        (stop_ws hw3 (stop_cons _ (by decide)))
      have ih2 := pMembers_app hm n r (by simp at hn; omega)
      have hk' := key_app hw hk hw1 (w2 ++ (v ++ (w3 ++ 0x2C :: (m ++ 0x7D :: r))))
      simp only [List.append_assoc, List.cons_append]
      rw [pMembers, hk'.1]
      simp only [hk'.2, Option.bind_some, ih]
      simp [skip_ws hw3, skip, wsByte, ih2]
end

/-- The parser accepts exactly the texts of the grammar. -/
theorem parse_iff (l : List UInt8) : parse l = true ↔ Text l := by
  constructor
  · intro h
    rw [parse] at h
    split at h
    · rename_i r hr
      obtain ⟨w, v, hw, hv, rfl⟩ := (parse_sound _).1 _ _ hr
      obtain ⟨w', hw', h2⟩ := skip_eq r
      have : skip r = [] := by simpa using h
      rw [this, List.append_nil] at h2
      subst h2
      exact ⟨w, v, r, hw, hv, hw', rfl⟩
    · cases h
  · rintro ⟨w, v, w', hw, hv, hw', rfl⟩
    have hs : Stop w' := by simpa using stop_ws hw' stop_nil
    have := pValue_app hv (2 * (w ++ (v ++ w')).length + 2) w w' (by simp; omega) hw hs
    have h2 : skip w' = [] := by simpa [skip] using skip_ws hw' (l := [])
    rw [parse, this]; simp [h2]


theorem skip_length (l : List UInt8) : (skip l).length ≤ l.length := by
  obtain ⟨w, _, h⟩ := skip_eq l
  have := congrArg List.length h
  simp at this; omega

theorem pValue_lt {n : Nat} {l r : List UInt8} (h : pValue n l = some r) : r.length < l.length := by
  obtain ⟨w, v, _, hv, rfl⟩ := (parse_sound n).1 _ _ h
  obtain ⟨b, t, rfl, _⟩ := value_head hv
  simp; omega

theorem pChars_lt {l r : List UInt8} (h : pChars l = some r) : r.length < l.length := by
  obtain ⟨c, _, rfl⟩ := pChars_eq h
  simp; omega

theorem byte_lt {b : UInt8} {l r : List UInt8} (h : byte b l = some r) : r.length < l.length := by
  rw [byte_eq h]; simp

/-- With enough steps, the number of steps does not matter. -/
theorem fuel (n : Nat) : ∀ m,
    (∀ l, 2 * l.length + 2 ≤ n → 2 * l.length + 2 ≤ m → pValue n l = pValue m l) ∧
    (∀ l, 2 * l.length + 3 ≤ n → 2 * l.length + 3 ≤ m → pElements n l = pElements m l) ∧
    (∀ l, 2 * l.length + 3 ≤ n → 2 * l.length + 3 ≤ m → pMembers n l = pMembers m l) := by
  induction n with
  | zero => intro m; refine ⟨?_, ?_, ?_⟩ <;> intro l h <;> omega
  | succ n ih =>
    intro m
    cases m with
    | zero => refine ⟨?_, ?_, ?_⟩ <;> intro l _ h <;> omega
    | succ m =>
      obtain ⟨i1, i2, i3⟩ := ih m
      refine ⟨fun l h1 h2 => ?_, fun l h1 h2 => ?_, fun l h1 h2 => ?_⟩
      · rw [pValue, pValue]
        have hl := skip_length l
        cases hs : skip l with
        | nil => rfl
        | cons b t =>
          have ht := skip_length t
          rw [hs, List.length_cons] at hl
          dsimp only
          cases hs' : skip t with
          | nil => rfl
          | cons c t' =>
            rw [hs'] at ht
            simp only [i2 (c :: t') (by omega) (by omega), i3 (c :: t') (by omega) (by omega)]
      · rw [pElements, pElements, i1 l (by omega) (by omega)]
        cases hv : pValue m l with
        | none => rfl
        | some r =>
          have := pValue_lt hv
          have hr := skip_length r
          dsimp only
          cases hs : skip r with
          | nil => rfl
          | cons c t =>
            rw [hs, List.length_cons] at hr
            simp only [i2 t (by omega) (by omega)]
      · rw [pMembers, pMembers]
        cases hk : (byte 0x22 (skip l)).bind pChars with
        | none => rfl
        | some r =>
          have h3 : r.length < l.length := by
            obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp hk
            have := byte_lt ha; have := pChars_lt hb; have := skip_length l; omega
          have h4 : (byte 0x3A (skip r)).bind (pValue n) = (byte 0x3A (skip r)).bind (pValue m) := by
            cases hb : byte 0x3A (skip r) with
            | none => rfl
            | some a =>
              have := byte_lt hb; have := skip_length r
              exact i1 a (by omega) (by omega)
          simp only [h4]
          cases hv : (byte 0x3A (skip r)).bind (pValue m) with
          | none => rfl
          | some a =>
            have h5 : a.length < l.length := by
              obtain ⟨x, ha, hb⟩ := Option.bind_eq_some_iff.mp hv
              have := byte_lt ha; have := pValue_lt hb; have := skip_length r; omega
            have ha := skip_length a
            dsimp only
            cases hs : skip a with
            | nil => rfl
            | cons c t =>
              rw [hs, List.length_cons] at ha
              simp only [i3 t (by omega) (by omega)]

/-- A value: what is left after it. -/
def V (l : List UInt8) : Option (List UInt8) := pValue (2 * l.length + 2) l
/-- The elements of an array, up to its `]`. -/
def E (l : List UInt8) : Option (List UInt8) := pElements (2 * l.length + 3) l
/-- The members of an object, up to its `}`. -/
def M (l : List UInt8) : Option (List UInt8) := pMembers (2 * l.length + 3) l

theorem V_lt {l r : List UInt8} (h : V l = some r) : r.length < l.length := pValue_lt h

theorem V_skip (l : List UInt8) : V (skip l) = V l := by
  have := skip_length l
  rw [V, V, ← pValue_skip _ l]
  exact (fuel _ _).1 _ (by omega) (by omega)

theorem E_skip (l : List UInt8) : E (skip l) = E l := by
  have := skip_length l
  rw [E, E, ← pElements_skip _ l]
  exact (fuel _ _).2.1 _ (by omega) (by omega)

theorem M_skip (l : List UInt8) : M (skip l) = M l := by
  have := skip_length l
  rw [M, M, ← pMembers_skip _ l]
  exact (fuel _ _).2.2 _ (by omega) (by omega)

/-- What a value is, after its white space. -/
def V' : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: t =>
    if b = 0x7B then
      match skip t with
      | c :: t' => if c = 0x7D then some t' else M (c :: t')
      | [] => none
    else if b = 0x5B then
      match skip t with
      | c :: t' => if c = 0x5D then some t' else E (c :: t')
      | [] => none
    else if b = 0x22 then pChars t
    else if b = 0x2D ∨ digit b then pNumber (b :: t)
    else if b = 0x74 then (byte 0x72 t).bind fun t => (byte 0x75 t).bind (byte 0x65)
    else if b = 0x66 then (byte 0x61 t).bind fun t => (byte 0x6C t).bind fun t => (byte 0x73 t).bind (byte 0x65)
    else if b = 0x6E then (byte 0x75 t).bind fun t => (byte 0x6C t).bind (byte 0x6C)
    else none

theorem V_eq (l : List UInt8) : V l = V' (skip l) := by
  rw [V, pValue]
  have hl := skip_length l
  cases hs : skip l with
  | nil => rfl
  | cons b t =>
    have ht := skip_length t
    rw [hs, List.length_cons] at hl
    simp only [V']
    cases hs' : skip t with
    | nil => rfl
    | cons c t' =>
      rw [hs'] at ht
      simp only [E, M, (fuel (2 * l.length + 1) (2 * (c :: t').length + 3)).2.1 (c :: t') (by omega) (by omega),
        (fuel (2 * l.length + 1) (2 * (c :: t').length + 3)).2.2 (c :: t') (by omega) (by omega)]

theorem E_eq (l : List UInt8) : E l = (V l).bind fun r =>
    match skip r with
    | c :: r => if c = 0x5D then some r else if c = 0x2C then E r else none
    | [] => none := by
  rw [E, pElements, ← V]
  cases hv : V l with
  | none => rfl
  | some r =>
    have := V_lt hv
    have hr := skip_length r
    simp only [Option.bind_some]
    cases hs : skip r with
    | nil => rfl
    | cons c t =>
      rw [hs, List.length_cons] at hr
      simp only [E, (fuel (2 * l.length + 2) (2 * t.length + 3)).2.1 t (by omega) (by omega)]

theorem M_eq (l : List UInt8) : M l = ((byte 0x22 (skip l)).bind pChars).bind fun r =>
    ((byte 0x3A (skip r)).bind V).bind fun r =>
    match skip r with
    | c :: r => if c = 0x7D then some r else if c = 0x2C then M r else none
    | [] => none := by
  rw [M, pMembers]
  cases hk : (byte 0x22 (skip l)).bind pChars with
  | none => rfl
  | some r =>
    have h3 : r.length < l.length := by
      obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.mp hk
      have := byte_lt ha; have := pChars_lt hb; have := skip_length l; omega
    have h4 : (byte 0x3A (skip r)).bind (pValue (2 * l.length + 2)) = (byte 0x3A (skip r)).bind V := by
      cases hb : byte 0x3A (skip r) with
      | none => rfl
      | some a =>
        have := byte_lt hb; have := skip_length r
        exact (fuel _ _).1 a (by omega) (by omega)
    simp only [h4, Option.bind_some]
    cases hv : (byte 0x3A (skip r)).bind V with
    | none => rfl
    | some a =>
      have h5 : a.length < l.length := by
        obtain ⟨x, ha, hb⟩ := Option.bind_eq_some_iff.mp hv
        have := byte_lt ha; have := V_lt hb; have := skip_length r; omega
      have ha := skip_length a
      simp only [Option.bind_some]
      cases hs : skip a with
      | nil => rfl
      | cons c t =>
        rw [hs, List.length_cons] at ha
        simp only [M, (fuel (2 * l.length + 2) (2 * t.length + 3)).2.2 t (by omega) (by omega)]

/-- A JSON text is a value and white space. -/
theorem text_iff (l : List UInt8) : Text l ↔ ∃ r, V l = some r ∧ skip r = [] := by
  rw [← parse_iff, parse, ← V]
  cases V l with
  | none => simp
  | some r => simp

/-! ### Some texts, to check the grammar itself -/

/-- `t` is a text by the grammar. The parser decides it. -/
def isText (t : String) : Bool := parse t.toUTF8.toList

example : isText "{\"a\": [1, -2.5e+3, true, null], \"\": \"x\\u00e9\\n\"}" = true := by decide +kernel
example : isText " 0 " = true := by decide +kernel
example : isText "[]" = true := by decide +kernel
example : isText "\"é\"" = true := by decide +kernel
example : isText "" = false := by decide +kernel
example : isText "[1,]" = false := by decide +kernel
example : isText "{\"a\" 1}" = false := by decide +kernel
example : isText "01" = false := by decide +kernel
example : isText "1." = false := by decide +kernel
example : isText "+1" = false := by decide +kernel
example : isText "nul" = false := by decide +kernel
example : isText "\"\\x\"" = false := by decide +kernel
example : isText "\"a\tb\"" = false := by decide +kernel
example : isText "1 2" = false := by decide +kernel

end JSON

open JSON (V E M skip pChars pNumber byte wsByte digit digits hex)

theorem i0 : Int64.toInt 0 = 0 := rfl

/-- The bytes of `s` from `i` on. -/
def rest (s : Slice UInt8) (i : Int64) : List UInt8 := s.data.toList.drop i.toInt.toNat

theorem lt_len {i : Int64} {s : Slice UInt8} : i < s.len ↔ i.toInt < s.data.size := by
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size]

theorem eq_len {i : Int64} {s : Slice UInt8} : i = s.len ↔ i.toInt = s.data.size := by
  rw [← Int64.toInt_inj, Slice.toInt_len, Slice.size]

theorem add_lit {i k : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ 2 ^ 21) (hk : 0 ≤ k.toInt ∧ k.toInt ≤ 4) :
    (i + k).toInt = i.toInt + k.toInt := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem succ {i : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ 2 ^ 21) : (i + 1).toInt = i.toInt + 1 :=
  add_lit h0 h (by decide)

theorem rest_cons {s : Slice UInt8} {i : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576) :
    rest s i = s.at! i.toInt.toNat :: rest s (i + 1) := by
  rw [rest, rest, succ h0 (by omega), show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega]
  have : i.toInt.toNat < s.data.toList.length := by rw [Array.length_toList]; omega
  rw [List.drop_eq_getElem_cons this]
  congr 1
  simp only [Slice.at!, Array.getElem_toList]
  rw [getElem!_pos s.data _ (by omega)]

theorem rest_nil {s : Slice UInt8} {i : Int64} (h : (s.data.size : Int) ≤ i.toInt) : rest s i = [] := by
  rw [rest, List.drop_eq_nil_iff, Array.length_toList]; omega

theorem ws_iff {b : UInt8} : (b = 32 ∨ b = 9 ∨ b = 10 ∨ b = 13) ↔ wsByte b = true := by
  simp [wsByte, or_assoc]

/-- What a function of the checker returns, for a parser that gives `g`: the
index after the part, or false. -/
def Good (s : Slice UInt8) (i : Int64) (g : Option (List UInt8)) (r : Int64 × Bool) : Prop :=
  if r.2 = true then i.toInt ≤ r.1.toInt ∧ r.1.toInt ≤ s.data.size ∧ g = some (rest s r.1) else g = none

/-- The loops here: `F` of what is left stays the same. -/
def Inv (s : Slice UInt8) (F : List UInt8 → Option (List UInt8)) (i : Int64) (done : Bool)
    (j : Int64) (ret : Option (Int64 × Bool)) : Prop :=
  match ret with
  | some r => done = true ∧ Good s i (F (rest s i)) r
  | none => i.toInt ≤ j.toInt ∧ (done = false → j.toInt ≤ s.data.size ∧ F (rest s j) = F (rest s i)) ∧
      (done = true → F (rest s i) = none)

theorem swap (l : Lean.Loop) (init : Int64 × Option (Int64 × Bool))
    (f : Unit → _ → GoM (ForInStep _)) (I J : Bool → _ → Prop) (m : _ → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk J) m := rfl


section inv
variable {s : Slice UInt8} {F : List UInt8 → Option (List UInt8)} {i j j' : Int64} {ret : Option (Int64 × Bool)}
  {g : Option (List UInt8)} {r : Int64 × Bool}

theorem Good.mono (h : Good s j g r) (hi : i.toInt ≤ j.toInt) : Good s i g r := by
  unfold Good at *
  split at h
  · rename_i hr; rw [ite_eq_left hr]; exact ⟨by omega, h.2⟩
  · rename_i hr; rw [ite_eq_right hr]; exact h

theorem Good.no (h : g = none) : Good s i g (j, false) := h
theorem Good.yes (h : g = some (rest s j)) (h1 : i.toInt ≤ j.toInt) (h2 : j.toInt ≤ s.data.size) : Good s i g (j, true) :=
  ⟨h1, h2, h⟩

theorem Inv.init (h : i.toInt ≤ s.data.size) : Inv s F i false i none :=
  ⟨Int.le_refl _, fun _ => ⟨h, rfl⟩, fun h => (by cases h)⟩

theorem Inv.none (h : Inv s F i false j ret) :
    ret = Option.none ∧ i.toInt ≤ j.toInt ∧ j.toInt ≤ s.data.size ∧ F (rest s j) = F (rest s i) := by
  cases ret with
  | none => exact ⟨rfl, h.1, h.2.1 rfl⟩
  | some r => exact absurd h.1 (by decide)

theorem Inv.step (h : Inv s F i false j ret) (h0 : 0 ≤ i.toInt) (hs : s.data.size ≤ 1048576) (hj : j < s.len)
    (hw : s.data[j.toInt.toNat]! = 32 ∨ s.data[j.toInt.toNat]! = 9 ∨ s.data[j.toInt.toNat]! = 10 ∨ s.data[j.toInt.toNat]! = 13)
    (hF : ∀ b l, wsByte b = true → F (b :: l) = F l) : Inv s F i false (j + 1) ret := by
  obtain ⟨rfl, h1, h2, h3⟩ := h.none
  have hj := lt_len.mp hj
  have e := succ (i := j) (by omega) (by omega)
  refine ⟨by omega, fun _ => ⟨by omega, ?_⟩, fun h => (by cases h)⟩
  rw [← h3, rest_cons (i := j) (by omega) hj hs]
  exact (hF _ _ (ws_iff.mp hw)).symm

theorem Inv.out (h : Inv s F i false j ret) (hg : Good s i (F (rest s j)) r) : Inv s F i true j' (some r) := by
  obtain ⟨rfl, h1, h2, h3⟩ := h.none
  exact ⟨rfl, h3 ▸ hg⟩

theorem Inv.stop (h : Inv s F i false j ret) (hj : ¬ j < s.len) (hF : F [] = Option.none) : Inv s F i true j ret := by
  obtain ⟨rfl, h1, h2, h3⟩ := h.none
  have hj := mt lt_len.mpr hj
  refine ⟨h1, fun h => (by cases h), fun _ => ?_⟩
  rw [← h3, rest_nil (by omega), hF]

theorem Inv.good (h : Inv s F i true j ret) (hr : ret = some r) : Good s i (F (rest s i)) r := by subst hr; exact h.2
theorem Inv.fall (h : Inv s F i true j ret) (hr : ret = Option.none) : Good s i (F (rest s i)) (j', false) := by
  subst hr; exact Good.no (h.2.2 rfl)

theorem less {m : Nat} (h : ((s.data.size : Int) - j.toInt).toNat = m ∧ Inv s F i false j ret) (h0 : 0 ≤ i.toInt)
    (hj : j < s.len) (hs : s.data.size ≤ 1048576) : ((s.data.size : Int) - (j + 1).toInt).toNat < m := by
  obtain ⟨_, h1, h2, h3⟩ := h.2.none
  have hj := lt_len.mp hj
  rw [succ (by omega) (by omega)]; omega
end inv

theorem byte_drop (c : UInt8) (s : Slice UInt8) (n : Nat) :
    byte c (s.data.toList.drop n) = if n < s.data.size ∧ s.data[n]! = c then some (s.data.toList.drop (n + 1)) else none := by
  by_cases h : n < s.data.size
  · rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact h), byte, Array.getElem_toList, getElem!_pos s.data _ h]
    simp [h]
  · rw [List.drop_eq_nil_iff.mpr (by rw [Array.length_toList]; omega), ite_eq_right (fun x => h x.1)]; rfl

theorem lit3 (a b c : UInt8) (s : Slice UInt8) (n : Nat) :
    ((byte a (s.data.toList.drop n)).bind fun t => (byte b t).bind (byte c)) =
      if n + 3 ≤ s.data.size ∧ s.data[n]! = a ∧ s.data[n + 1]! = b ∧ s.data[n + 2]! = c
      then some (s.data.toList.drop (n + 3)) else none := by
  rw [byte_drop]
  split
  · rename_i h1
    rw [Option.bind_some, byte_drop]
    split
    · rename_i h2
      rw [Option.bind_some, byte_drop]
      split
      · rename_i h3; rw [ite_eq_left ⟨by omega, h1.2, h2.2, h3.2⟩]
      · rename_i h3; rw [ite_eq_right fun h => h3 ⟨by omega, h.2.2.2⟩]
    · rename_i h2; rw [ite_eq_right fun h => h2 ⟨by omega, h.2.2.1⟩]; rfl
  · rename_i h1; rw [ite_eq_right fun h => h1 ⟨by omega, h.2.1⟩]; rfl

theorem lit4 (a b c d : UInt8) (s : Slice UInt8) (n : Nat) :
    ((byte a (s.data.toList.drop n)).bind fun t => (byte b t).bind fun t => (byte c t).bind (byte d)) =
      if n + 4 ≤ s.data.size ∧ s.data[n]! = a ∧ s.data[n + 1]! = b ∧ s.data[n + 2]! = c ∧ s.data[n + 3]! = d
      then some (s.data.toList.drop (n + 4)) else none := by
  rw [byte_drop]
  split
  · rename_i h1
    rw [Option.bind_some, lit3]
    split
    · rename_i h2; rw [ite_eq_left ⟨by omega, h1.2, h2.2⟩]
    · rename_i h2; rw [ite_eq_right fun h => h2 ⟨by omega, h.2.2⟩]
  · rename_i h1; rw [ite_eq_right fun h => h1 ⟨by omega, h.2.1⟩]; rfl

macro "lit" h0:term : tactic => `(tactic| (
  try simp only [Go2Lean.natCast_eq_cast] at *
  have e1 := add_lit $h0 (k := 1) (by omega) (by decide)
  have e2 := add_lit $h0 (k := 2) (by omega) (by decide)
  have e3 := add_lit $h0 (k := 3) (by omega) (by decide)
  have e4 := add_lit $h0 (k := 4) (by omega) (by decide)
  simp only [show Int64.toInt 1 = 1 from rfl, show Int64.toInt 2 = 2 from rfl, show Int64.toInt 3 = 3 from rfl,
    show Int64.toInt 4 = 4 from rfl, Int64.le_iff_toInt_le, Slice.toInt_len, Slice.size, Go2Lean.natCast_eq_cast] at *
  first
    | omega
    | (simp only [e1, e2, e3, e4, Int.toNat_add $h0 (show (0 : Int) ≤ 1 by decide),
        Int.toNat_add $h0 (show (0 : Int) ≤ 2 by decide), Int.toNat_add $h0 (show (0 : Int) ≤ 3 by decide), decide_eq_true_eq,
        show Int.toNat 1 = 1 from rfl, show Int.toNat 2 = 2 from rfl, show Int.toNat 3 = 3 from rfl] at *
       simp only [rest, lit3, lit4]
       first
         | (refine Good.no (ite_eq_right fun h => ?_)
            obtain ⟨h, _⟩ := h
            first | omega | (simp_all; done))
         | (have e3 := add_lit $h0 (k := 3) (by omega) (by decide)
            have e4 := add_lit $h0 (k := 4) (by omega) (by decide)
            simp only [show Int64.toInt 3 = 3 from rfl, show Int64.toInt 4 = 4 from rfl] at e3 e4
            refine Good.yes ?_ (by omega) (by omega)
            rw [ite_eq_left ⟨by omega, by simp_all⟩, rest]
            congr 2; omega))))

theorem validtrue_spec (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ validtrue s i ⦃ Good s i ((byte 0x72 (rest s i)).bind fun t => (byte 0x75 t).bind (byte 0x65)) ⦄ := by
  unfold validtrue
  vcgen
  all_goals lit h0

theorem validfalse_spec (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ validfalse s i ⦃ Good s i ((byte 0x61 (rest s i)).bind fun t => (byte 0x6C t).bind fun t => (byte 0x73 t).bind (byte 0x65)) ⦄ := by
  unfold validfalse
  vcgen
  all_goals lit h0

theorem validnull_spec (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ validnull s i ⦃ Good s i ((byte 0x75 (rest s i)).bind fun t => (byte 0x6C t).bind (byte 0x6C)) ⦄ := by
  unfold validnull
  vcgen
  all_goals lit h0

macro "tidy" : tactic => `(tactic| (
  all_goals try simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure,
    Lean.Order.CompleteLattice.ofProp_prop_eq, Slice.size, Go2Lean.natCast_eq_cast] at *))

theorem skip_step (F : List UInt8 → Option (List UInt8)) (b : UInt8) (l : List UInt8) (h : wsByte b = true) :
    F (skip (b :: l)) = F (skip l) := by rw [skip, ite_eq_left h]

theorem head {s : Slice UInt8} {j : Int64} (h0 : 0 ≤ j.toInt) (hj : j < s.len) (hs : s.data.size ≤ 1048576)
    (hw : ¬ (s.data[j.toInt.toNat]! = 32 ∨ s.data[j.toInt.toNat]! = 9 ∨ s.data[j.toInt.toNat]! = 10 ∨ s.data[j.toInt.toNat]! = 13)) :
    skip (rest s j) = s.data[j.toInt.toNat]! :: rest s (j + 1) := by
  rw [rest_cons h0 (lt_len.mp hj) hs, skip, ite_eq_right (mt ws_iff.mpr hw)]

/-- The byte that `validcomma` looks for: what is after the white space. -/
def comma (e : UInt8) (l : List UInt8) : Option (List UInt8) :=
  match skip l with
  | c :: t => if c = 0x2C ∨ c = e then some (c :: t) else none
  | [] => none

macro "loop" h0:term ", " h:term ", " hs:term : tactic => `(tactic| (
  all_goals try first
    | exact Inv.init $h
    | exact Inv.good ‹_› ‹_›
    | exact Inv.fall ‹_› ‹_›
    | exact Inv.stop (And.right ‹_ ∧ Inv _ _ _ _ _ _›) ‹_› rfl
    | exact less ‹_› $h0 ‹_› $hs
    | exact Inv.step (And.right ‹_ ∧ Inv _ _ _ _ _ _›) $h0 $hs ‹_› ‹_› (skip_step _)
    | (have hb := (And.right ‹_ ∧ Inv _ _ _ _ _ _›).none
       have hl := lt_len.mp ‹_ < _›
       omega)))

macro "out" h0:term ", " hs:term : tactic => `(tactic| (
  have hb := (And.right ‹_ ∧ Inv _ _ _ _ _ _›).none
  have hl := lt_len.mp ‹_ < Slice.len _›
  have hu := succ (Int.le_trans $h0 hb.2.1) (by omega)
  refine Inv.out (And.right ‹_ ∧ Inv _ _ _ _ _ _›) ?_
  try dsimp only
  try unfold comma
  rw [head (Int.le_trans $h0 hb.2.1) ‹_› $hs ‹_›]))

theorem validcolon_spec (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ validcolon s i ⦃ Good s i (byte 0x3A (skip (rest s i))) ⦄ := by
  unfold validcolon
  simp only []
  rw [swap (J := fun d x => Inv s (fun l => byte 0x3A (skip l)) i d x.1 x.2)]
  vcgen
  tidy
  loop h0, h, hs
  case vc8 => out h0, hs; exact Good.yes (by rw [byte, ite_eq_left ‹_›]) (by omega) (by omega)
  case vc9 => out h0, hs; exact Good.no (by rw [byte, ite_eq_right ‹_›])

theorem validcomma_spec (s : Slice UInt8) (i : Int64) (e : UInt8) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ validcomma s i e ⦃ Good s i (comma e (rest s i)) ⦄ := by
  unfold validcomma
  simp only []
  rw [swap (J := fun d x => Inv s (comma e) i d x.1 x.2)]
  vcgen
  tidy
  loop h0, h, hs
  case vc7 => exact Inv.step (And.right ‹_ ∧ Inv _ _ _ _ _ _›) h0 hs ‹_› ‹_› (fun b l h => by simp only [comma, skip, h, ite_true])
  case vc8 => out h0, hs; exact Good.yes (by dsimp only; rw [ite_eq_left (.inl ‹_›)]; exact congrArg some (rest_cons (Int.le_trans h0 (And.right ‹_ ∧ Inv _ _ _ _ _ _›).none.2.1) (lt_len.mp ‹_ < Slice.len _›) hs).symm) (by omega) (by omega)
  case vc9 => out h0, hs; exact Good.yes (by dsimp only; rw [ite_eq_left (.inr ‹_›)]; exact congrArg some (rest_cons (Int.le_trans h0 (And.right ‹_ ∧ Inv _ _ _ _ _ _›).none.2.1) (lt_len.mp ‹_ < Slice.len _›) hs).symm) (by omega) (by omega)
  case vc10 => out h0, hs; exact Good.no (ite_eq_right (fun h => h.elim ‹_› ‹_›))

theorem swap3 (l : Lean.Loop) (init : Int64 × Option (Int64 × Bool) × Int64)
    (f : Unit → _ → GoM (ForInStep _)) (I : Bool → _ → Prop) (J : _ → Bool → _ → Prop) (m : _ → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk (J init)) m := rfl

theorem ishex_spec (c : UInt8) : ⦃ True ⦄ ishex c ⦃ fun b => b = hex c ⦄ := by
  unfold ishex
  vcgen
  have key : ∀ n : Fin 256, (decide (((UInt8.ofNat n.val ≥ 48 ∧ UInt8.ofNat n.val ≤ 57) ∨ (UInt8.ofNat n.val ≥ 97 ∧ UInt8.ofNat n.val ≤ 102)) ∨
      (UInt8.ofNat n.val ≥ 65 ∧ UInt8.ofNat n.val ≤ 70))) = hex (UInt8.ofNat n.val) := by decide +kernel
  have := key ⟨c.toNat, c.toNat_lt⟩
  simpa only [UInt8.ofNat_toNat] using this

/-- `n` hexadecimal digits, and the rest of a string. -/
def hexs : Nat → List UInt8 → Option (List UInt8)
  | 0, l => pChars l
  | n + 1, b :: l => if hex b then hexs n l else none
  | _ + 1, [] => none

theorem E75 : JSON.escByte 0x75 = false := rfl

theorem pChars_u (l : List UInt8) : pChars (0x5C :: 0x75 :: l) = hexs 4 l := by
  rw [gjson.JSON.pChars.eq_def]
  simp only [show ¬ ((0x5C : UInt8) < 0x20) by decide, show JSON.escByte 0x75 = false from rfl, ite_true, ite_false, Bool.false_eq_true]
  match l with
  | [] => rfl
  | [a] => simp [hexs]
  | [a, b] => simp [hexs]
  | [a, b, c] => simp [hexs]
  | a :: b :: c :: d :: l =>
    simp only [hexs]
    cases hex a <;> cases hex b <;> cases hex c <;> cases hex d <;> simp

def HexInv (s : Slice UInt8) (x : Int64 × Option (Int64 × Bool) × Int64) (d : Bool)
    (y : Int64 × Option (Int64 × Bool) × Int64) : Prop :=
  match y.2.1 with
  | some r => d = true ∧ r.2 = false ∧ hexs 4 (rest s (x.1 + 1)) = none
  | none => 0 ≤ y.2.2.toInt ∧ y.2.2.toInt ≤ 4 ∧ y.1.toInt = x.1.toInt + y.2.2.toInt ∧ y.1.toInt < s.data.size ∧
      hexs (4 - y.2.2.toInt.toNat) (rest s (y.1 + 1)) = hexs 4 (rest s (x.1 + 1)) ∧ (d = true → y.2.2.toInt = 4)

section str
variable {s : Slice UInt8} {i j j' j'' k k' : Int64} {ret : Option (Int64 × Bool)} {r : Int64 × Bool}
  {x : Int64 × Option (Int64 × Bool) × Int64}

theorem HexInv.init (hr : ret = none) (hj : j.toInt < s.data.size) : HexInv s (j, ret, 0) false (j, ret, 0) := by
  subst hr
  exact ⟨by simp [i0], by simp [i0], by simp [i0], hj, rfl, by simp⟩

theorem HexInv.none (h : HexInv s x false (j, ret, k)) : ret = Option.none ∧ 0 ≤ k.toInt ∧ k.toInt ≤ 4 ∧
    j.toInt = x.1.toInt + k.toInt ∧ j.toInt < s.data.size ∧ hexs (4 - k.toInt.toNat) (rest s (j + 1)) = hexs 4 (rest s (x.1 + 1)) := by
  cases ret with
  | none => exact ⟨rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  | some r => exact absurd h.1 (by decide)

theorem HexInv.stop (h : HexInv s x false (j, ret, k)) (hk : ¬ k < 4) : HexInv s x true (j, ret, k) := by
  obtain ⟨rfl, h1, h2, h3, h4, h5⟩ := h.none
  have : ¬ k.toInt < 4 := fun h => hk (Int64.lt_iff_toInt_lt.mpr h)
  exact ⟨h1, h2, h3, h4, h5, fun _ => by dsimp only; omega⟩

theorem HexInv.short (h : HexInv s x false (j, ret, k)) (h0 : 0 ≤ x.1.toInt) (hs : s.data.size ≤ 1048576) (hk : k < 4)
    (hj : j + 1 ≥ s.len) : HexInv s x true (j', some (j'', false), k') := by
  obtain ⟨rfl, h1, h2, h3, h4, h5⟩ := h.none
  have hk : k.toInt < 4 := Int64.lt_iff_toInt_lt.mp hk
  have hj := Int64.le_iff_toInt_le.mp hj
  rw [Slice.toInt_len, Slice.size] at hj
  refine ⟨rfl, rfl, ?_⟩
  rw [← h5, rest_nil hj, show 4 - k.toInt.toNat = (3 - k.toInt.toNat) + 1 by omega]; rfl

theorem HexInv.bad (h : HexInv s x false (j, ret, k)) (h0 : 0 ≤ x.1.toInt) (hs : s.data.size ≤ 1048576) (hk : k < 4)
    (hj : ¬ j + 1 ≥ s.len) (hb : hex s.data[(j + 1).toInt.toNat]! = false) : HexInv s x true (j', some (j'', false), k') := by
  obtain ⟨rfl, h1, h2, h3, h4, h5⟩ := h.none
  have hk : k.toInt < 4 := Int64.lt_iff_toInt_lt.mp hk
  have hj := mt Int64.le_iff_toInt_le.mpr hj
  rw [Slice.toInt_len, Slice.size] at hj
  have e := succ (i := j) (by omega) (by omega)
  refine ⟨rfl, rfl, ?_⟩
  rw [← h5, rest_cons (by omega) (by omega) hs, show 4 - k.toInt.toNat = (3 - k.toInt.toNat) + 1 by omega, hexs]
  exact ite_eq_right (fun h => by rw [show s.at! _ = s.data[(j + 1).toInt.toNat]! from rfl, hb] at h; cases h)

theorem HexInv.step (h : HexInv s x false (j, ret, k)) (h0 : 0 ≤ x.1.toInt) (hs : s.data.size ≤ 1048576) (hk : k < 4)
    (hj : ¬ j + 1 ≥ s.len) (hb : hex s.data[(j + 1).toInt.toNat]! = true) : HexInv s x false (j + 1, ret, k + 1) := by
  obtain ⟨rfl, h1, h2, h3, h4, h5⟩ := h.none
  have hk : k.toInt < 4 := Int64.lt_iff_toInt_lt.mp hk
  have hj := mt Int64.le_iff_toInt_le.mpr hj
  rw [Slice.toInt_len, Slice.size] at hj
  have e := succ (i := j) (by omega) (by omega)
  have e2 := succ (i := k) (by omega) (by omega)
  refine ⟨by simp only [e2]; omega, by simp only [e2]; omega, by simp only [e, e2]; omega, by simp only; omega, ?_, by simp⟩
  rw [← h5, rest_cons (i := j + 1) (by omega) (by omega) hs, show 4 - k.toInt.toNat = (3 - k.toInt.toNat) + 1 by omega, hexs]
  simp only [e2, show 4 - (k.toInt + 1).toNat = 3 - k.toInt.toNat by omega]
  exact (ite_eq_left hb).symm

theorem Inv.jump {F : List UInt8 → Option (List UInt8)} (h : Inv s F i false j ret) (h1 : j.toInt ≤ k.toInt) (h2 : k.toInt ≤ s.data.size)
    (h3 : F (rest s k) = F (rest s j)) : Inv s F i false k ret := by
  obtain ⟨rfl, a, b, c⟩ := h.none
  exact ⟨by omega, fun _ => ⟨h2, by rw [h3, c]⟩, fun h => (by cases h)⟩

/-- A byte of a string that is alone. -/
theorem plain (h0 : 0 ≤ j.toInt) (hj : j < s.len) (hs : s.data.size ≤ 1048576) (h1 : ¬ s.data[j.toInt.toNat]! < 32)
    (h2 : ¬ s.data[j.toInt.toNat]! = 92) :
    pChars (rest s j) = if s.data[j.toInt.toNat]! = 34 then some (rest s (j + 1)) else pChars (rest s (j + 1)) := by
  rw [rest_cons h0 (lt_len.mp hj) hs, gjson.JSON.pChars.eq_def]
  simp only [show s.at! j.toInt.toNat = s.data[j.toInt.toNat]! from rfl, h1, h2, ite_false]

theorem control (h0 : 0 ≤ j.toInt) (hj : j < s.len) (hs : s.data.size ≤ 1048576) (h1 : s.data[j.toInt.toNat]! < 32) :
    pChars (rest s j) = none := by
  rw [rest_cons h0 (lt_len.mp hj) hs, gjson.JSON.pChars.eq_def]
  simp only [show s.at! j.toInt.toNat = s.data[j.toInt.toNat]! from rfl, h1, ite_true]

theorem last (h0 : 0 ≤ j.toInt) (hj : j < s.len) (hs : s.data.size ≤ 1048576) (h1 : s.data[j.toInt.toNat]! = 92)
    (h2 : j + 1 = s.len) : pChars (rest s j) = none := by
  have := eq_len.mp h2
  rw [rest_cons h0 (lt_len.mp hj) hs, rest_nil (by omega), show s.at! j.toInt.toNat = s.data[j.toInt.toNat]! from rfl, h1]; rfl

theorem escaped (h0 : 0 ≤ j.toInt) (hj : j < s.len) (hs : s.data.size ≤ 1048576) (h1 : s.data[j.toInt.toNat]! = 92)
    (h2 : ¬ j + 1 = s.len) : (j + 1).toInt < s.data.size ∧ (j + 1).toInt = j.toInt + 1 ∧
    pChars (rest s j) = pChars (0x5C :: s.data[(j + 1).toInt.toNat]! :: rest s (j + 1 + 1)) := by
  have h2 := mt eq_len.mpr h2
  have hj := lt_len.mp hj
  have e := succ (i := j) h0 (by omega)
  refine ⟨by omega, e, ?_⟩
  rw [rest_cons h0 hj hs, rest_cons (i := j + 1) (by omega) (by omega) hs,
    show s.at! j.toInt.toNat = s.data[j.toInt.toNat]! from rfl, h1]

theorem esc_iff {b : UInt8} : (b = 34 ∨ b = 92 ∨ b = 47 ∨ b = 98 ∨ b = 102 ∨ b = 110 ∨ b = 114 ∨ b = 116) ↔ JSON.escByte b = true := by
  simp [JSON.escByte, or_assoc]

theorem pChars_esc {b : UInt8} (l : List UInt8) (h : JSON.escByte b = true) : pChars (0x5C :: b :: l) = pChars l := by
  rw [gjson.JSON.pChars.eq_def]
  simp [h]

theorem pChars_bad {b : UInt8} (l : List UInt8) (h : ¬ JSON.escByte b = true) (h2 : ¬ b = 117) : pChars (0x5C :: b :: l) = none := by
  rw [gjson.JSON.pChars.eq_def]
  simp [h, h2]
theorem Inv.lo {F : List UInt8 → Option (List UInt8)} {m : Prop} (h : m ∧ Inv s F i false j ret) (h0 : 0 ≤ i.toInt) : 0 ≤ j.toInt :=
  Int.le_trans h0 h.2.none.2.1

theorem u_case (h0 : 0 ≤ j.toInt) (hj : j < s.len) (hs : s.data.size ≤ 1048576) (h1 : s.data[j.toInt.toNat]! = 92)
    (h2 : ¬ j + 1 = s.len) (h3 : s.data[(j + 1).toInt.toNat]! = 117) : pChars (rest s j) = hexs 4 (rest s (j + 1 + 1)) := by
  rw [(escaped h0 hj hs h1 h2).2.2, h3]; exact pChars_u _

/-- After the four digits. -/
theorem HexInv.done {y : Int64 × Option (Int64 × Bool) × Int64} (h : HexInv s x true y) (hr : ¬ y.2.1.isSome = true) :
    y.2.1 = Option.none ∧ y.1.toInt = x.1.toInt + 4 ∧ y.1.toInt < s.data.size ∧ pChars (rest s (y.1 + 1)) = hexs 4 (rest s (x.1 + 1)) := by
  obtain ⟨a, b, c⟩ := y
  cases b with
  | some r => exact absurd rfl hr
  | none =>
    have := h.2.2.2.2.2 rfl
    have h3 := h.2.2.1
    have h4 := h.2.2.2.2.1
    dsimp only at *
    refine ⟨rfl, by omega, h.2.2.2.1, ?_⟩
    rw [← h4, this]; rfl

theorem HexInv.failed {y : Int64 × Option (Int64 × Bool) × Int64} (h : HexInv s x true y) (hr : y.2.1.isSome = true) :
    ∃ r, y.2.1 = some (r, false) ∧ hexs 4 (rest s (x.1 + 1)) = Option.none := by
  obtain ⟨a, b, c⟩ := y
  cases b with
  | none => cases hr
  | some r => obtain ⟨r, t⟩ := r; obtain ⟨_, h1, h2⟩ := h; dsimp only at h1; subst h1; exact ⟨r, rfl, h2⟩
end str

attribute [local irreducible] Inv HexInv pChars Good rest in
set_option maxHeartbeats 1000000 in
theorem validstring_spec (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ validstring s i ⦃ Good s i (pChars (rest s i)) ⦄ := by
  unfold validstring
  simp only []
  rw [swap (J := fun d x => Inv s pChars i d x.1 x.2)]
  simp only [swap3 (J := HexInv s)]
  vcgen [ishex_spec]
  tidy
  case vc1 => exact Inv.init h
  case vc2 => rename_i hI _ _ hr; exact Inv.good hI hr
  case vc3 => rename_i hI hr; exact Inv.fall hI hr
  case vc4 => rename_i hj hI; exact Inv.lo hI h0
  case vc5 => rename_i hj hI; exact lt_len.mp hj
  case vc6 => rename_i hj _ hc hI; exact Inv.out hI.2 (Good.no (control (Inv.lo hI h0) hj hs hc))
  case vc7 => rename_i hj _ hc hI; exact Inv.lo hI h0
  case vc8 => rename_i hj _ hc hI; exact lt_len.mp hj
  case vc9 => rename_i hj _ _ _ hb hl hI; exact Inv.out hI.2 (Good.no (last (Inv.lo hI h0) hj hs hb hl))
  case vc10 => rename_i hj _ _ _ hb hl hI; have hp := Inv.lo hI h0; have := escaped hp hj hs hb hl; omega
  case vc11 => rename_i hj _ _ _ hb hl hI; have hp := Inv.lo hI h0; have := escaped hp hj hs hb hl; omega
  case vc12 =>
    rename_i hj _ _ _ hb hl _ he hI
    have hp := Inv.lo hI h0
    have he := escaped hp hj hs hb hl
    rw [succ (by omega) (by omega)]; omega
  case vc13 =>
    rename_i j _ _ hj _ _ _ hb hl _ hq hI
    have hp := Inv.lo hI h0
    have he := escaped hp hj hs hb hl
    have e := succ (i := j + 1) (by omega) (by omega)
    exact Inv.jump hI.2 (by omega) (by omega) (by rw [he.2.2, pChars_esc _ (esc_iff.mp hq)])
  case vc14 =>
    rename_i hj _ _ _ hb hl _ _ hu hI
    exact HexInv.init hI.2.none.1 (escaped (Inv.lo hI h0) hj hs hb hl).1
  case vc15 =>
    rename_i hj _ _ _ hb hl _ _ hu _ _ _ hH hr hI
    obtain ⟨r, h1, h2⟩ := HexInv.failed hH hr
    dsimp only at h1; rw [h1]
    exact Inv.out hI.2 (Good.no ((u_case (Inv.lo hI h0) hj hs hb hl hu).trans h2))
  case vc16 =>
    rename_i hj _ _ _ hb hl _ _ hu _ _ _ hH hr hI
    have hp := Inv.lo hI h0
    have he := escaped hp hj hs hb hl
    obtain ⟨h1, h2, h3, h4⟩ := HexInv.done hH hr
    dsimp only at h1 h2 h3 h4
    rw [succ (by omega) (by omega)]; omega
  case vc17 =>
    rename_i hj _ _ _ hb hl _ _ hu j2 _ _ hH hr hI
    have hp := Inv.lo hI h0
    have he := escaped hp hj hs hb hl
    obtain ⟨h1, h2, h3, h4⟩ := HexInv.done hH hr
    dsimp only at h1 h2 h3 h4
    rw [h1, ← hI.2.none.1]
    have e := succ (i := j2) (by omega) (by omega)
    exact Inv.jump hI.2 (by omega) (by omega) (h4.trans (u_case hp hj hs hb hl hu).symm)
  case vc18 =>
    rename_i hj _ _ _ hb hl _ _ hu _ _ _ _ hk hx hI hH
    have hp := Inv.lo hI h0
    exact HexInv.short hH.2 (by have := escaped hp hj hs hb hl; dsimp only; omega) hs hk hx
  case vc19 =>
    rename_i hj _ _ _ hb hl _ _ hu _ _ _ _ hk hx hI hH
    have hp := Inv.lo hI h0
    have he := escaped hp hj hs hb hl
    have hn := hH.2.none
    dsimp only at hn
    rw [succ (by omega) (by omega)]; omega
  case vc20 =>
    rename_i hj _ _ _ hb hl _ _ hu _ _ _ _ hk hx hI hH
    have := mt Int64.le_iff_toInt_le.mpr hx
    rw [Slice.toInt_len, Slice.size] at this
    omega
  case vc21 =>
    rename_i hj _ _ _ hb hl _ _ hu _ _ _ _ hk hx _ _ hz hI hH
    have hp := Inv.lo hI h0
    exact HexInv.bad hH.2 (by have := escaped hp hj hs hb hl; dsimp only; omega) hs hk hx (by simpa using hz)
  case vc22 =>
    rename_i hj _ _ _ hb hl _ _ hu _ _ _ _ hk hx _ _ hz hI hH
    have hn := hH.2.none
    have hk := Int64.lt_iff_toInt_lt.mp hk
    dsimp only at hn
    have i4 : Int64.toInt 4 = 4 := rfl
    rw [succ (by omega) (by omega)]; omega
  case vc23 =>
    rename_i hj _ _ _ hb hl _ _ hu _ _ _ _ hk hx _ _ hz hI hH
    have hp := Inv.lo hI h0
    exact HexInv.step hH.2 (by have := escaped hp hj hs hb hl; dsimp only; omega) hs hk hx (by simpa using hz)
  case vc24 => rename_i hk hI hH; exact HexInv.stop hH.2 hk
  case vc25 =>
    rename_i hj _ _ _ hb hl _ hq hu hI
    exact Inv.out hI.2 (Good.no ((escaped (Inv.lo hI h0) hj hs hb hl).2.2.trans (pChars_bad _ (mt esc_iff.mpr hq) hu)))
  case vc26 => rename_i hI; exact Inv.lo hI h0
  case vc27 => rename_i hj _ _ _ _ hI; exact lt_len.mp hj
  case vc28 =>
    rename_i hj _ h1 _ h2 _ h3 hI
    have hp := Inv.lo hI h0
    have hj' := lt_len.mp hj
    have e := succ hp (by omega)
    have := hI.2.none
    exact Inv.out hI.2 (Good.yes ((plain hp hj hs h1 h2).trans (ite_eq_left h3)) (by omega) (by omega))
  case vc29 => rename_i hj _ h1 _ h2 _ h3 hI; exact less hI h0 hj hs
  case vc30 =>
    rename_i hj _ h1 _ h2 _ h3 hI
    have hp := Inv.lo hI h0
    have hj' := lt_len.mp hj
    have e := succ hp (by omega)
    exact Inv.jump hI.2 (by omega) (by omega) ((plain hp hj hs h1 h2).trans (ite_eq_right h3)).symm
  case vc31 => rename_i hj hI; exact Inv.stop hI.2 hj (by rw [gjson.JSON.pChars.eq_def])

/-- The loops over digits. -/
def DigInv (s : Slice UInt8) (i : Int64) (d : Bool) (j : Int64) : Prop :=
  i.toInt ≤ j.toInt ∧ j.toInt ≤ s.data.size ∧ digits (rest s j) = digits (rest s i) ∧ (d = true → digits (rest s i) = rest s j)

theorem swap1 (l : Lean.Loop) (init : Int64)
    (f : Unit → _ → GoM (ForInStep _)) (I : Bool → _ → Prop) (J : _ → Bool → _ → Prop) (m : _ → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk (J init)) m := rfl

/-- The part of `validnumber` for one digit or more, and then `k`. -/
def nDig (k : Int64 → GoM (Int64 × Bool)) (data : Slice UInt8) (i : Int64) : GoM (Int64 × Bool) := do
  let mut i_1 := i
  if i_1 = data.len then
    return (i_1, false)
  if (← if ((← data.get i_1) < 48) then pure true else (do return decide ((← data.get i_1) > 57))) then
    return (i_1, false)
  i_1 := i_1 + 1
  while i_1 < data.len
    invariant done =>
      True
    decreasing ((data.size : Int) - i_1.toInt).toNat
  do
    if (← if ((← data.get i_1) ≥ 48) then (do return decide ((← data.get i_1) ≤ 57)) else pure false) then
      i_1 := i_1 + 1
      continue
    break
  k i_1

/-- The part of `validnumber` for the exponent. -/
def nExp (data : Slice UInt8) (i : Int64) : GoM (Int64 × Bool) := do
  let mut i_1 := i
  if i_1 = data.len then
    return (i_1, true)
  if (← if ((← data.get i_1) = 101) then pure true else (do return decide ((← data.get i_1) = 69))) then
    i_1 := i_1 + 1
    if i_1 = data.len then
      return (i_1, false)
    if (← if ((← data.get i_1) = 43) then pure true else (do return decide ((← data.get i_1) = 45))) then
      i_1 := i_1 + 1
    nDig (fun j => pure (j, true)) data i_1
  else
    return (i_1, true)

/-- `validnumber` from the fraction on. -/
def nFrac (data : Slice UInt8) (i : Int64) : GoM (Int64 × Bool) := do
  let mut i_1 := i
  if i_1 = data.len then
    return (i_1, true)
  if (← data.get i_1) = 46 then
    i_1 := i_1 + 1
    nDig (nExp data) data i_1
  else
    nExp data i_1

/-- `validnumber` from the integer on. -/
def nInt (data : Slice UInt8) (i : Int64) : GoM (Int64 × Bool) := do
  let mut i_1 := i
  if i_1 = data.len then
    return (i_1, false)
  if (← data.get i_1) = 48 then
    i_1 := i_1 + 1
  else
    while i_1 < data.len
      invariant done =>
        True
      decreasing ((data.size : Int) - i_1.toInt).toNat
    do
      if (← if ((← data.get i_1) ≥ 48) then (do return decide ((← data.get i_1) ≤ 57)) else pure false) then
        i_1 := i_1 + 1
        continue
      break
  nFrac data i_1

theorem validnumber_eq (data : Slice UInt8) (i : Int64) : validnumber data i = (do
    let mut i_1 := i
    i_1 := i_1 - 1
    if (← data.get i_1) = 45 then
      i_1 := i_1 + 1
      if i_1 = data.len then
        return (i_1, false)
      if (← if ((← data.get i_1) < 48) then pure true else (do return decide ((← data.get i_1) > 57))) then
        return (i_1, false)
    nInt data i_1) := rfl

theorem digit_iff {b : UInt8} : digit b = true ↔ 48 ≤ b ∧ b ≤ 57 := by simp [digit]

section num
variable {s : Slice UInt8} {i j : Int64} {m : Nat}

theorem DigInv.init (h : i.toInt ≤ s.data.size) : DigInv s i false i := ⟨Int.le_refl _, h, rfl, by simp⟩

theorem DigInv.step (h : DigInv s i false j) (h0 : 0 ≤ i.toInt) (hs : s.data.size ≤ 1048576) (hj : j < s.len)
    (h1 : 48 ≤ s.data[j.toInt.toNat]!) (h2 : s.data[j.toInt.toNat]! ≤ 57) : DigInv s i false (j + 1) := by
  have hj := lt_len.mp hj
  obtain ⟨a, b, c, _⟩ := h
  have e := succ (i := j) (by omega) (by omega)
  refine ⟨by omega, by omega, ?_, by simp⟩
  rw [← c, rest_cons (i := j) (by omega) hj hs, digits]
  exact (ite_eq_left (digit_iff.mpr ⟨h1, h2⟩)).symm

theorem DigInv.last (h : DigInv s i false j) (h0 : 0 ≤ i.toInt) (hs : s.data.size ≤ 1048576) (hj : j < s.len)
    (h1 : ¬ (48 ≤ s.data[j.toInt.toNat]! ∧ s.data[j.toInt.toNat]! ≤ 57)) : DigInv s i true j := by
  have hj := lt_len.mp hj
  obtain ⟨a, b, c, _⟩ := h
  refine ⟨a, b, c, fun _ => ?_⟩
  rw [← c, rest_cons (i := j) (by omega) hj hs, digits]
  exact ite_eq_right (mt digit_iff.mp h1)

theorem DigInv.stop (h : DigInv s i false j) (hj : ¬ j < s.len) : DigInv s i true j := by
  have hj := mt lt_len.mpr hj
  obtain ⟨a, b, c, _⟩ := h
  refine ⟨a, b, c, fun _ => ?_⟩
  rw [← c, rest_nil (by omega)]; rfl

theorem DigInv.less (h : ((s.data.size : Int) - j.toInt).toNat = m ∧ DigInv s i false j) (h0 : 0 ≤ i.toInt)
    (hj : j < s.len) (hs : s.data.size ≤ 1048576) : ((s.data.size : Int) - (j + 1).toInt).toNat < m := by
  obtain ⟨h, h1, h2, h3⟩ := h
  have hj := lt_len.mp hj
  rw [succ (by omega) (by omega)]; omega

theorem in_len (h : i.toInt ≤ s.data.size) (hi : ¬ i = s.len) : i.toInt < s.data.size := by
  have := mt eq_len.mpr hi; omega

theorem rest_end (hi : i = s.len) : rest s i = [] := rest_nil (by have := eq_len.mp hi; omega)

theorem no_digit {K : List UInt8 → Option (List UInt8)} (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : ¬ (48 ≤ s.data[i.toInt.toNat]! ∧ s.data[i.toInt.toNat]! ≤ 57)) : (JSON.digits1 (rest s i)).bind K = none := by
  rw [rest_cons h0 h hs, JSON.digits1, ite_eq_right (mt digit_iff.mp h1)]; rfl

theorem some_digit {K : List UInt8 → Option (List UInt8)} (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : ¬ s.data[i.toInt.toNat]! < 48) (h2 : ¬ decide (57 < s.data[i.toInt.toNat]!) = true) (hD : DigInv s (i + 1) true j) :
    K (rest s j) = (JSON.digits1 (rest s i)).bind K := by
  have := digit_iff.mpr ⟨UInt8.not_lt.mp h1, UInt8.not_lt.mp (fun h => h2 (decide_eq_true h))⟩
  rw [rest_cons h0 h hs, JSON.digits1, ite_eq_left this, hD.2.2.2 rfl]; rfl

theorem bind_some' (x : Option (List UInt8)) : x.bind some = x := by cases x <;> rfl

theorem DigInv.lo {d : Bool} (h : DigInv s i d j) : i.toInt ≤ j.toInt := h.1
theorem DigInv.hi {d : Bool} (h : DigInv s i d j) : j.toInt ≤ s.data.size := h.2.1

theorem exp_last (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : s.data[i.toInt.toNat]! = 101 ∨ s.data[i.toInt.toNat]! = 69) (h2 : i + 1 = s.len) : JSON.pExp (rest s i) = none := by
  rw [rest_cons h0 h hs, JSON.pExp, ite_eq_left h1, rest_end h2]; rfl

theorem exp_sign (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : s.data[i.toInt.toNat]! = 101 ∨ s.data[i.toInt.toNat]! = 69) (h2 : ¬ i + 1 = s.len)
    (h3 : s.data[(i + 1).toInt.toNat]! = 43 ∨ s.data[(i + 1).toInt.toNat]! = 45) :
    (JSON.digits1 (rest s (i + 1 + 1))).bind some = JSON.pExp (rest s i) := by
  have e := succ h0 (by omega)
  rw [rest_cons h0 h hs, JSON.pExp, ite_eq_left h1, rest_cons (i := i + 1) (by omega) (in_len (by omega) h2) hs, JSON.pSign, ite_eq_left h3]
  exact bind_some' _

theorem exp_plain (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : s.data[i.toInt.toNat]! = 101 ∨ s.data[i.toInt.toNat]! = 69) (h2 : ¬ i + 1 = s.len)
    (h3 : ¬ (s.data[(i + 1).toInt.toNat]! = 43 ∨ s.data[(i + 1).toInt.toNat]! = 45)) :
    (JSON.digits1 (rest s (i + 1))).bind some = JSON.pExp (rest s i) := by
  have e := succ h0 (by omega)
  rw [rest_cons h0 h hs, JSON.pExp, ite_eq_left h1, rest_cons (i := i + 1) (by omega) (in_len (by omega) h2) hs, JSON.pSign, ite_eq_right h3]
  exact bind_some' _

theorem exp_none (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : ¬ (s.data[i.toInt.toNat]! = 101 ∨ s.data[i.toInt.toNat]! = 69)) : JSON.pExp (rest s i) = some (rest s i) := by
  rw [rest_cons h0 h hs, JSON.pExp, ite_eq_right h1]

theorem frac_dot (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : s.data[i.toInt.toNat]! = 46) : JSON.pFrac (rest s i) = JSON.digits1 (rest s (i + 1)) := by
  rw [rest_cons h0 h hs, JSON.pFrac]; exact ite_eq_left h1

theorem frac_none (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : ¬ s.data[i.toInt.toNat]! = 46) : JSON.pFrac (rest s i) = some (rest s i) := by
  rw [rest_cons h0 h hs, JSON.pFrac]; exact ite_eq_right h1
end num

attribute [local irreducible] DigInv Good rest in
set_option maxHeartbeats 1000000 in
theorem nDig_spec (k : Int64 → GoM (Int64 × Bool)) (K : List UInt8 → Option (List UInt8)) (s : Slice UInt8) (i : Int64)
    (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576)
    (hk : ∀ j : Int64, 0 ≤ j.toInt → j.toInt ≤ s.data.size → ⦃ True ⦄ k j ⦃ Good s j (K (rest s j)) ⦄) :
    ⦃ True ⦄ nDig k s i ⦃ Good s i ((JSON.digits1 (rest s i)).bind K) ⦄ := by
  unfold nDig
  simp only []
  simp only [swap1 (J := DigInv s)]
  vcgen [hk]
  tidy
  case vc1 => rename_i hi; exact Good.no (by rw [rest_end hi]; rfl)
  case vc2 | vc5 => exact h0
  case vc3 => rename_i hi; exact in_len h hi
  case vc6 => rename_i hi _ _; exact in_len h hi
  case vc4 => rename_i hi _ h1; exact Good.no (no_digit h0 (in_len h hi) hs (fun h => absurd h.1 (UInt8.not_le.mpr h1)))
  case vc7 => rename_i hi _ _ _ h1; exact Good.no (no_digit h0 (in_len h hi) hs (fun h => absurd h.2 (UInt8.not_le.mpr (of_decide_eq_true h1))))
  all_goals
    rename ¬ i = s.len => hi
    have hl := in_len h hi
    have e := succ h0 (by omega)
  case vc8 => exact DigInv.init (by omega)
  case vc9 =>
    rename_i h1 _ h2 _ hD _ _ hG
    exact (some_digit h0 hl hs h1 h2 hD) ▸ hG.mono (by have := hD.lo; omega)
  case vc10 => rename_i hD; have := hD.lo; omega
  case vc11 => rename_i hD; exact hD.hi
  case vc12 => rename_i hj hD; have := hD.2.lo; omega
  case vc13 => rename_i hj hD; exact lt_len.mp hj
  case vc14 => rename_i hj _ _ hD; have := hD.2.lo; omega
  case vc15 => rename_i hj _ _ hD; exact lt_len.mp hj
  case vc16 => rename_i hj _ _ _ _ hD; exact DigInv.less hD (by omega) hj hs
  case vc17 => rename_i hj _ h1 _ h2 hD; exact DigInv.step hD.2 (by omega) hs hj h1 (of_decide_eq_true h2)
  case vc18 => rename_i hj _ h1 _ h2 hD; exact DigInv.last hD.2 (by omega) hs hj (fun h => h2 (decide_eq_true h.2))
  case vc19 => rename_i hj _ h1 hD; exact DigInv.last hD.2 (by omega) hs hj (fun h => h1 h.1)
  case vc20 => rename_i hj hD; exact DigInv.stop hD.2 hj

theorem exp_nil : JSON.pExp [] = some [] := rfl
theorem frac_nil : (JSON.pFrac []).bind JSON.pExp = some [] := rfl

theorem next {s : Slice UInt8} {i : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576) (h2 : ¬ i + 1 = s.len) :
    (i + 1).toInt = i.toInt + 1 ∧ (i + 1).toInt < s.data.size ∧ (i + 1 + 1).toInt = i.toInt + 2 := by
  have e := succ h0 (by omega)
  have := in_len (by omega) h2
  have e2 := succ (i := i + 1) (by omega) (by omega)
  omega

attribute [local irreducible] Good rest JSON.pExp JSON.digits1 in
theorem nExp_spec (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ nExp s i ⦃ Good s i (JSON.pExp (rest s i)) ⦄ := by
  unfold nExp
  simp only []
  vcgen [nDig_spec _ some]
  tidy
  case vc1 => rename_i hi; exact Good.yes (by rw [rest_end hi]; exact exp_nil) (Int.le_refl _) h
  all_goals try first
    | exact hs
    | exact h0
    | exact Good.yes rfl (Int.le_refl _) ‹_›
  all_goals
    rename ¬ i = s.len => hi
    have hl := in_len h hi
    try simp only [decide_eq_true_eq] at *
  all_goals first
    | exact hl
    | exact Good.no (exp_last h0 hl hs (by simp_all) ‹i + 1 = s.len›)
    | exact Good.yes (exp_none h0 hl hs (fun h => h.elim ‹_› ‹_›)) (Int.le_refl _) h
    | (rename ¬ i + 1 = s.len => h2
       have hn := next h0 hl hs h2
       first
         | omega
         | (rename Good _ _ _ _ => hG
            first
              | exact (exp_sign h0 hl hs (by simp_all) h2 (by simp_all)) ▸ hG.mono (by omega)
              | exact (exp_plain h0 hl hs (by simp_all) h2 (by simp_all)) ▸ hG.mono (by omega)))
    | trace_state

attribute [local irreducible] Good rest JSON.pExp JSON.digits1 JSON.pFrac in
theorem nFrac_spec (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ nFrac s i ⦃ Good s i ((JSON.pFrac (rest s i)).bind JSON.pExp) ⦄ := by
  unfold nFrac
  simp only []
  vcgen [nDig_spec _ JSON.pExp, nExp_spec]
  tidy
  case vc1 => rename_i hi; exact Good.yes (by rw [rest_end hi]; exact frac_nil) (Int.le_refl _) h
  all_goals try first
    | exact hs
    | exact h0
    | exact h
    | assumption
  all_goals
    rename ¬ i = s.len => hi
    have hl := in_len h hi
    have e := succ h0 (by omega)
  all_goals first
    | omega
    | (rename Good _ _ _ _ => hG
       first
         | (rw [frac_dot h0 hl hs ‹_›]; exact hG.mono (by omega))
         | (rw [frac_none h0 hl hs ‹_›]; exact hG))
    | trace_state

/-- `pNumber` after the sign. -/
def afterSign (l : List UInt8) : Option (List UInt8) := ((JSON.pInt l).bind JSON.pFrac).bind JSON.pExp

theorem sign_nil : afterSign [] = none := rfl

theorem int_zero {s : Slice UInt8} {i : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : s.data[i.toInt.toNat]! = 48) : (JSON.pFrac (rest s (i + 1))).bind JSON.pExp = afterSign (rest s i) := by
  rw [rest_cons h0 h hs, afterSign, JSON.pInt]
  rw [ite_eq_left h1]; rfl

theorem int_digits {s : Slice UInt8} {i j : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : ¬ s.data[i.toInt.toNat]! = 48) (h2 : digit s.data[i.toInt.toNat]! = true) (hD : DigInv s i true j) :
    (JSON.pFrac (rest s j)).bind JSON.pExp = afterSign (rest s i) := by
  have h3 := hD.2.2.2 rfl
  rw [rest_cons h0 h hs, JSON.digits] at h3
  rw [rest_cons h0 h hs, afterSign, JSON.pInt]
  rw [ite_eq_right h1, JSON.digits1]
  rw [ite_eq_left h2] at h3 ⊢
  rw [h3]; rfl

attribute [local irreducible] DigInv Good rest JSON.pExp JSON.digits1 JSON.pFrac afterSign digit in
theorem nInt_spec (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ nInt s i ⦃ fun r => (i.toInt < s.data.size → digit s.data[i.toInt.toNat]! = true) → Good s i (afterSign (rest s i)) r ⦄ := by
  unfold nInt
  simp only []
  simp only [swap1 (J := DigInv s)]
  vcgen [nFrac_spec]
  tidy
  case vc1 => rename_i hi _; exact Good.no (by rw [rest_end hi]; exact sign_nil)
  all_goals try first
    | exact hs
    | exact h0
  all_goals
    rename ¬ i = s.len => hi
    have hl := in_len h hi
    have e := succ h0 (by omega)
  case vc3 => exact hl
  case vc4 => rename_i h1 _ _ hG _; exact (int_zero h0 hl hs h1) ▸ hG.mono (by omega)
  case vc5 | vc6 => omega
  case vc8 => exact DigInv.init h
  case vc9 => rename_i h1 _ hD _ _ hG hd; exact (int_digits h0 hl hs h1 (hd hl) hD) ▸ hG.mono hD.lo
  case vc10 => rename_i hD; have := hD.lo; omega
  case vc11 => rename_i hD; exact hD.hi
  case vc13 => rename_i hj hD; have := hD.2.lo; omega
  case vc14 => rename_i hj hD; exact lt_len.mp hj
  case vc15 => rename_i hj _ _ hD; have := hD.2.lo; omega
  case vc16 => rename_i hj _ _ hD; exact lt_len.mp hj
  case vc17 => rename_i hj _ _ _ _ hD; exact DigInv.less hD h0 hj hs
  case vc18 => rename_i hj _ h1 _ h2 hD; exact DigInv.step hD.2 h0 hs hj h1 (of_decide_eq_true h2)
  case vc19 => rename_i hj _ h1 _ h2 hD; exact DigInv.last hD.2 h0 hs hj (fun h => h2 (decide_eq_true h.2))
  case vc20 => rename_i hj _ h1 hD; exact DigInv.last hD.2 h0 hs hj (fun h => h1 h.1)
  case vc21 => rename_i hj hD; exact DigInv.stop hD.2 hj

/-- What `validnumber` needs: the byte before `i` is `-` or a digit. -/
def Head (b : UInt8) : Prop := b = 45 ∨ digit b = true

theorem number_minus {s : Slice UInt8} {i : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : s.data[i.toInt.toNat]! = 45) : afterSign (rest s (i + 1)) = pNumber (rest s i) := by
  rw [rest_cons h0 h hs, pNumber]
  rw [ite_eq_left h1]
  cases ha : JSON.pInt (rest s (i + 1)) with
  | none => rw [afterSign, ha]; rfl
  | some x => rw [afterSign, ha]; rfl

theorem number_plain {s : Slice UInt8} {i : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : ¬ s.data[i.toInt.toNat]! = 45) : afterSign (rest s i) = pNumber (rest s i) := by
  rw [rest_cons h0 h hs, pNumber]
  rw [ite_eq_right h1, afterSign]
  cases JSON.pInt (s.at! i.toInt.toNat :: rest s (i + 1)) <;> rfl

theorem sign_none {s : Slice UInt8} {i : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt < s.data.size) (hs : s.data.size ≤ 1048576)
    (h1 : ¬ digit s.data[i.toInt.toNat]! = true) : afterSign (rest s i) = none := by
  rw [rest_cons h0 h hs, afterSign, JSON.pInt]
  rw [ite_eq_right (fun h => h1 (by rw [show s.data[i.toInt.toNat]! = 0x30 from h]; decide)), JSON.digits1, ite_eq_right h1]; rfl

attribute [local irreducible] Good rest afterSign pNumber digit in
theorem number_from (s : Slice UInt8) (j : Int64) (h0 : 0 ≤ j.toInt) (h : j.toInt < s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ (do
      let mut i_1 := j
      if (← s.get i_1) = 45 then
        i_1 := i_1 + 1
        if i_1 = s.len then
          return (i_1, false)
        if (← if ((← s.get i_1) < 48) then pure true else (do return decide ((← s.get i_1) > 57))) then
          return (i_1, false)
      nInt s i_1 : GoM (Int64 × Bool)) ⦃ fun r => Head s.data[j.toInt.toNat]! → Good s j (pNumber (rest s j)) r ⦄ := by
  simp only []
  vcgen [nInt_spec]
  tidy
  case vc1 | vc15 => exact h0
  case vc2 => exact h
  case vc13 | vc17 => exact hs
  case vc14 =>
    rename_i h1 _ _ hG hH
    exact (number_plain h0 h hs h1) ▸ hG (fun _ => hH.resolve_left h1)
  case vc16 => omega
  case vc3 => rename_i h1 h2 _; exact Good.no (by rw [← number_minus h0 h hs h1, rest_end h2]; exact sign_nil)
  all_goals
    rename ¬ j + 1 = s.len => h2
    have hn := next h0 h hs h2
  case vc4 | vc7 | vc11 => omega
  case vc5 | vc8 | vc12 => omega
  case vc6 =>
    rename_i h1 _ h3 _
    exact Good.no (by
      rw [← number_minus h0 h hs h1]
      exact sign_none (by omega) hn.2.1 hs (fun hd => absurd (digit_iff.mp hd).1 (UInt8.not_le.mpr h3)))
  case vc9 =>
    rename_i h1 _ _ _ h3 _
    exact Good.no (by
      rw [← number_minus h0 h hs h1]
      exact sign_none (by omega) hn.2.1 hs (fun hd => absurd (digit_iff.mp hd).2 (UInt8.not_le.mpr (of_decide_eq_true h3))))
  case vc10 =>
    rename_i h1 _ h3 _ h4 _ _ hG _
    exact (number_minus h0 h hs h1) ▸ (hG (fun _ => digit_iff.mpr
      ⟨UInt8.not_lt.mp h3, UInt8.not_lt.mp (fun h => h4 (decide_eq_true h))⟩)).mono (by omega)

theorem validnumber_spec (s : Slice UInt8) (i : Int64) (h0 : 1 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ validnumber s i ⦃ fun r => Head s.data[(i - 1).toInt.toNat]! → Good s (i - 1) (pNumber (rest s (i - 1))) r ⦄ := by
  have e : (i - 1).toInt = i.toInt - 1 := by
    rw [Int64.toInt_sub]; exact Int.bmod_eq_of_le (by have : Int64.toInt 1 = 1 := rfl; omega) (by have : Int64.toInt 1 = 1 := rfl; omega)
  rw [validnumber_eq]
  exact number_from s (i - 1) (by omega) (by omega) hs

/-- An object after its `{`. -/
def Obj (l : List UInt8) : Option (List UInt8) :=
  match skip l with
  | c :: t => if c = 0x7D then some t else M (c :: t)
  | [] => none

/-- An array after its `[`. -/
def Arr (l : List UInt8) : Option (List UInt8) :=
  match skip l with
  | c :: t => if c = 0x5D then some t else E (c :: t)
  | [] => none

theorem V_step (b : UInt8) (l : List UInt8) (h : wsByte b = true) : V (b :: l) = V l := by
  rw [← JSON.V_skip, skip, ite_eq_left h, JSON.V_skip]

theorem V_nil : V [] = none := rfl

section any
variable {s : Slice UInt8} {j : Int64}

/-- What `validany` finds: a byte that is not white space. -/
theorem V_head (h0 : 0 ≤ j.toInt) (hj : j < s.len) (hs : s.data.size ≤ 1048576)
    (hw : ¬ (s.data[j.toInt.toNat]! = 32 ∨ s.data[j.toInt.toNat]! = 9 ∨ s.data[j.toInt.toNat]! = 10 ∨ s.data[j.toInt.toNat]! = 13)) :
    V (rest s j) = JSON.V' (s.data[j.toInt.toNat]! :: rest s (j + 1)) := by
  rw [JSON.V_eq, head h0 hj hs hw]

theorem V'_obj (l : List UInt8) : JSON.V' (0x7B :: l) = Obj l := rfl
theorem V'_arr (l : List UInt8) : JSON.V' (0x5B :: l) = Arr l := rfl
theorem V'_str (l : List UInt8) : JSON.V' (0x22 :: l) = pChars l := rfl
theorem V'_true (l : List UInt8) : JSON.V' (0x74 :: l) = (byte 0x72 l).bind fun t => (byte 0x75 t).bind (byte 0x65) := rfl
theorem V'_false (l : List UInt8) : JSON.V' (0x66 :: l) =
    (byte 0x61 l).bind fun t => (byte 0x6C t).bind fun t => (byte 0x73 t).bind (byte 0x65) := rfl
theorem V'_null (l : List UInt8) : JSON.V' (0x6E :: l) = (byte 0x75 l).bind fun t => (byte 0x6C t).bind (byte 0x6C) := rfl

theorem V'_num {b : UInt8} (l : List UInt8) (h : Head b) : JSON.V' (b :: l) = pNumber (b :: l) := by
  have := JSON.digit_ne h
  rw [JSON.V', ite_eq_right this.1, ite_eq_right this.2.1, ite_eq_right this.2.2]
  exact ite_eq_left h

theorem num_iff {b : UInt8} : (b = 45 ∨ b = 48 ∨ b = 49 ∨ b = 50 ∨ b = 51 ∨ b = 52 ∨ b = 53 ∨ b = 54 ∨ b = 55 ∨ b = 56 ∨ b = 57) ↔ Head b := by
  have key : ∀ n : Fin 256, (UInt8.ofNat n.val = 48 ∨ UInt8.ofNat n.val = 49 ∨ UInt8.ofNat n.val = 50 ∨ UInt8.ofNat n.val = 51 ∨
      UInt8.ofNat n.val = 52 ∨ UInt8.ofNat n.val = 53 ∨ UInt8.ofNat n.val = 54 ∨ UInt8.ofNat n.val = 55 ∨ UInt8.ofNat n.val = 56 ∨
      UInt8.ofNat n.val = 57) ↔ digit (UInt8.ofNat n.val) = true := by decide +kernel
  have := key ⟨b.toNat, b.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at this
  rw [Head, this]

theorem V'_other {b : UInt8} (l : List UInt8) (h1 : ¬ b = 0x7B) (h2 : ¬ b = 0x5B) (h3 : ¬ b = 0x22) (h4 : ¬ Head b)
    (h5 : ¬ b = 0x74) (h6 : ¬ b = 0x66) (h7 : ¬ b = 0x6E) : JSON.V' (b :: l) = none := by
  rw [JSON.V', ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
    ite_eq_right (show ¬ (b = 0x2D ∨ digit b = true) from h4), ite_eq_right h5, ite_eq_right h6, ite_eq_right h7]

theorem back {j : Int64} : j + 1 - 1 = j := by rw [Int64.add_sub_cancel]

/-- A call of `validany`: the index and the parser move one byte. -/
theorem Inv.call {s : Slice UInt8} {i j j' : Int64} {ret : Option (Int64 × Bool)} {m : Prop} {r : Int64 × Bool} {g : Option (List UInt8)}
    (hI : m ∧ Inv s V i false j ret) (h0 : 0 ≤ i.toInt) (hj : j < s.len) (hs : s.data.size ≤ 1048576)
    (hw : ¬ (s.data[j.toInt.toNat]! = 32 ∨ s.data[j.toInt.toNat]! = 9 ∨ s.data[j.toInt.toNat]! = 10 ∨ s.data[j.toInt.toNat]! = 13))
    (hG : Good s (j + 1) g r) (hg : JSON.V' (s.data[j.toInt.toNat]! :: rest s (j + 1)) = g) : Inv s V i true j' (some r) := by
  have hj' := lt_len.mp hj
  have hn := hI.2.none
  have e := succ (i := j) (by omega) (by omega)
  refine Inv.out hI.2 ?_
  rw [V_head (by omega) hj hs hw, hg]
  exact hG.mono (by omega)
end any

attribute [local irreducible] Inv Good rest JSON.V' V pNumber pChars Obj Arr Head byte in
set_option maxHeartbeats 1000000 in
theorem any_step (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576)
    (IO : ∀ j : Int64, i.toInt < j.toInt → j.toInt ≤ s.data.size → ⦃ True ⦄ validobject s j ⦃ Good s j (Obj (rest s j)) ⦄)
    (IA : ∀ j : Int64, i.toInt < j.toInt → j.toInt ≤ s.data.size → ⦃ True ⦄ validarray s j ⦃ Good s j (Arr (rest s j)) ⦄) :
    ⦃ True ⦄ validany s i ⦃ Good s i (V (rest s i)) ⦄ := by
  unfold validany
  simp only []
  rw [swap (J := fun d x => Inv s V i d x.1 x.2)]
  vcgen [IO, IA, validstring_spec, validnumber_spec, validtrue_spec, validfalse_spec, validnull_spec]
  tidy
  case vc1 => exact Inv.init h
  case vc2 => rename_i hI _ _ hr; exact Inv.good hI hr
  case vc3 => rename_i hI hr; exact Inv.fall hI hr
  all_goals rename _ ∧ Inv _ _ _ _ _ _ => hI
  case vc6 => rename_i hj _ hw; exact less hI h0 hj hs
  case vc7 => rename_i hj _ hw; exact Inv.step hI.2 h0 hs hj hw V_step
  case vc8 => rename_i hj _ hw hc _ _ _ hG; exact Inv.call hI h0 hj hs hw hG (by rw [hc]; exact V'_obj _)
  case vc13 => rename_i hj _ hw _ hc _ _ _ hG; exact Inv.call hI h0 hj hs hw hG (by rw [hc]; exact V'_arr _)
  case vc18 => rename_i hj _ hw _ _ hc _ _ hG; exact Inv.call hI h0 hj hs hw hG (by rw [hc]; exact V'_str _)
  case vc22 =>
    rename_i hj _ hw _ _ _ hc _ _ hG
    rw [back] at hG
    have hj' := lt_len.mp hj
    have hn := hI.2.none
    refine Inv.out hI.2 ?_
    rw [V_head (by omega) hj hs hw, V'_num _ (num_iff.mp hc)]
    have e := rest_cons (i := _) (by omega) hj' hs
    exact (e ▸ hG (num_iff.mp hc)).mono hn.2.1
  all_goals try (first | exact hs | (have hj := lt_len.mp ‹(_ : Int64) < s.len›; have hn := hI.2.none; have e := succ (Int.le_trans h0 hn.2.1) (by omega); omega))
  case vc26 => rename_i hj _ hw _ _ _ _ hc _ _ hG; exact Inv.call hI h0 hj hs hw hG (by rw [hc]; exact V'_true _)
  case vc30 => rename_i hj _ hw _ _ _ _ _ hc _ _ hG; exact Inv.call hI h0 hj hs hw hG (by rw [hc]; exact V'_false _)
  case vc34 => rename_i hj _ hw _ _ _ _ _ _ hc _ _ hG; exact Inv.call hI h0 hj hs hw hG (by rw [hc]; exact V'_null _)
  case vc38 =>
    rename_i hj _ hw h1 h2 h3 h4 h5 h6 h7
    refine Inv.out hI.2 (Good.no ?_)
    rw [V_head (Inv.lo hI h0) hj hs hw]
    exact V'_other _ h1 h2 h3 (mt num_iff.mpr h4) h5 h6 h7
  case vc39 => rename_i hj; exact Inv.stop hI.2 hj V_nil

theorem swapB (l : Lean.Loop) (init : Int64 × Bool × Option (Int64 × Bool))
    (f : Unit → _ → GoM (ForInStep _)) (I : Bool → _ → Prop) (J : _ → Bool → _ → Prop) (m : _ → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk (J init)) m := rfl

/-- The outer loop of `validarray`: after its inner loop, the index can be one
more than the length. -/
def ArrOut (s : Slice UInt8) (i : Int64) (d : Bool) (j : Int64) (ret : Option (Int64 × Bool)) : Prop :=
  Inv s Arr i d j ret ∨ (d = false ∧ ret = none ∧ j.toInt = s.data.size + 1 ∧ Arr (rest s i) = none)

/-- The inner loop of `validarray`. -/
def ArrIn (s : Slice UInt8) (i : Int64) (d : Bool) (j : Int64) (ret : Option (Int64 × Bool)) : Prop :=
  Inv s E i d j ret ∧ (ret = none → j.toInt ≤ s.data.size ∧ (d = true → j.toInt = s.data.size))

section arr
variable {s : Slice UInt8} {i j k j' : Int64} {ret : Option (Int64 × Bool)} {m : Nat} {r : Int64 × Bool} {d : Bool}

theorem Good.ok {g : Option (List UInt8)} (h : Good s i g (j, true)) :
    i.toInt ≤ j.toInt ∧ j.toInt ≤ s.data.size ∧ g = some (rest s j) := h

theorem Good.bad {g : Option (List UInt8)} (h : Good s i g (j, false)) : g = none := h

theorem comma_ok {e : UInt8} (hs : s.data.size ≤ 1048576) (h0 : 0 ≤ i.toInt) (h : Good s i (comma e (rest s i)) (j, true)) :
    i.toInt ≤ j.toInt ∧ j.toInt < s.data.size ∧ skip (rest s i) = s.data[j.toInt.toNat]! :: rest s (j + 1) ∧
    (s.data[j.toInt.toNat]! = 44 ∨ s.data[j.toInt.toNat]! = e) := by
  obtain ⟨h1, h2, h3⟩ := h.ok
  rw [comma] at h3
  split at h3
  · rename_i c t hc
    split at h3
    · rename_i hq
      have hl : j.toInt < s.data.size := by
        rcases Int.lt_or_le j.toInt s.data.size with h | h
        · exact h
        · rw [rest_nil h] at h3; cases h3
      rw [rest_cons (by omega) hl hs] at h3
      obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj h3)
      exact ⟨h1, hl, hc, hq⟩
    · cases h3
  · cases h3

theorem comma_bad {e : UInt8} (h : Good s i (comma e (rest s i)) (j, false)) :
    ∀ c t, skip (rest s i) = c :: t → ¬ c = e ∧ ¬ c = 0x2C := by
  have h3 := h.bad
  intro c t hc
  rw [comma, hc] at h3
  dsimp only at h3
  split at h3
  · cases h3
  · rename_i hq; exact ⟨fun h => hq (.inr h), fun h => hq (.inl h)⟩

theorem E_nil : E [] = none := rfl

theorem E_noValue (h : Good s i (V (rest s i)) (j, false)) : E (rest s i) = none := by
  rw [JSON.E_eq, h.bad]; rfl

theorem E_noComma (h : Good s i (V (rest s i)) (j, true)) (h2 : Good s j (comma 93 (rest s j)) (k, false)) : E (rest s i) = none := by
  rw [JSON.E_eq, h.ok.2.2, Option.bind_some]
  cases hc : skip (rest s j) with
  | nil => rfl
  | cons c t =>
    have := comma_bad h2 c t hc
    dsimp only
    rw [ite_eq_right this.1, ite_eq_right this.2]

theorem E_end (hs : s.data.size ≤ 1048576) (h0 : 0 ≤ j.toInt) (h : Good s i (V (rest s i)) (j, true)) (h2 : Good s j (comma 93 (rest s j)) (k, true))
    (h3 : s.data[k.toInt.toNat]! = 93) : E (rest s i) = some (rest s (k + 1)) := by
  rw [JSON.E_eq, h.ok.2.2, Option.bind_some, (comma_ok hs h0 h2).2.2.1]
  dsimp only
  rw [ite_eq_left h3]

theorem E_more (hs : s.data.size ≤ 1048576) (h0 : 0 ≤ j.toInt) (h : Good s i (V (rest s i)) (j, true)) (h2 : Good s j (comma 93 (rest s j)) (k, true))
    (h3 : ¬ s.data[k.toInt.toNat]! = 93) : E (rest s i) = E (rest s (k + 1)) := by
  have hc := comma_ok hs h0 h2
  rw [JSON.E_eq, h.ok.2.2, Option.bind_some, hc.2.2.1]
  dsimp only
  rw [ite_eq_right h3, ite_eq_left (hc.2.2.2.resolve_right h3)]

theorem Arr_step (b : UInt8) (l : List UInt8) (h : wsByte b = true) : Arr (b :: l) = Arr l := by
  rw [Arr, skip, ite_eq_left h]; rfl

theorem Arr_nil : Arr [] = none := rfl

theorem ArrOut.inv (h : ArrOut s i false j ret) (hj : j < s.len) : Inv s Arr i false j ret := by
  rcases h with h | h
  · exact h
  · have := lt_len.mp hj; omega

theorem ArrOut.stop (h : ArrOut s i false j ret) (hj : ¬ j < s.len) (hi : i.toInt ≤ s.data.size) : ArrOut s i true j ret := by
  rcases h with h | ⟨_, rfl, h2, h3⟩
  · exact .inl (Inv.stop h hj Arr_nil)
  · exact .inl ⟨by omega, fun h => (by cases h), fun _ => h3⟩

theorem ArrOut.done (h : ArrOut s i true j ret) : Inv s Arr i true j ret := by
  rcases h with h | h
  · exact h
  · exact absurd h.1 (by decide)

theorem ArrIn.inv (h : ArrIn s i d j ret) : Inv s E i d j ret := h.1
theorem ArrIn.hi (h : ArrIn s i true j none) : j.toInt = s.data.size := (h.2 rfl).2 rfl
theorem ArrIn.init (h : i.toInt ≤ s.data.size) (hr : ret = none) : ArrIn s i false i ret := by
  subst hr; exact ⟨Inv.init h, fun _ => ⟨h, by simp⟩⟩
theorem ArrIn.stop (h : ArrIn s i false j ret) (hj : ¬ j < s.len) : ArrIn s i true j ret := by
  have := mt lt_len.mpr hj
  exact ⟨Inv.stop h.1 hj E_nil, fun hr => ⟨(h.2 hr).1, fun _ => by have := (h.2 hr).1; omega⟩⟩
theorem ArrIn.out (h : ArrIn s i false j ret) (hg : Good s i (E (rest s j)) r) : ArrIn s i true j' (some r) :=
  ⟨Inv.out h.1 hg, fun h => (by cases h)⟩
theorem ArrIn.jump (h : ArrIn s i false j ret) (h1 : j.toInt ≤ k.toInt) (h2 : k.toInt ≤ s.data.size) (h3 : E (rest s k) = E (rest s j)) :
    ArrIn s i false k ret := ⟨Inv.jump h.1 h1 h2 h3, fun _ => ⟨h2, by simp⟩⟩

/-- An array that does not end at once has elements. -/
theorem Arr_elems (h0 : 0 ≤ j.toInt) (hj : j < s.len) (hs : s.data.size ≤ 1048576)
    (hw : ¬ (s.data[j.toInt.toNat]! = 32 ∨ s.data[j.toInt.toNat]! = 9 ∨ s.data[j.toInt.toNat]! = 10 ∨ s.data[j.toInt.toNat]! = 13))
    (h1 : ¬ s.data[j.toInt.toNat]! = 93) : Arr (rest s j) = E (rest s j) := by
  rw [Arr, head h0 hj hs hw]
  dsimp only
  rw [ite_eq_right h1]
  exact congrArg E (rest_cons h0 (lt_len.mp hj) hs).symm

theorem ArrOut.of (h : Inv s Arr i d j ret) : ArrOut s i d j ret := .inl h
theorem ArrOut.past (h : j.toInt = s.data.size + 1) (h2 : Arr (rest s i) = none) : ArrOut s i false j none := .inr ⟨rfl, rfl, h, h2⟩

theorem ArrOut.lo {m : Prop} (h : m ∧ ArrOut s i false j ret) (h0 : 0 ≤ i.toInt) (hj : j < s.len) :
    ret = none ∧ i.toInt ≤ j.toInt ∧ 0 ≤ j.toInt ∧ j.toInt < s.data.size ∧ Arr (rest s j) = Arr (rest s i) := by
  have hn := (h.2.inv hj).none
  exact ⟨hn.1, hn.2.1, by omega, lt_len.mp hj, hn.2.2.2⟩

theorem ArrIn.lo {m : Prop} (h : m ∧ ArrIn s i false j ret) (hj : j < s.len) :
    ret = none ∧ i.toInt ≤ j.toInt ∧ j.toInt < s.data.size ∧ E (rest s j) = E (rest s i) := by
  have hn := h.2.1.none
  exact ⟨hn.1, hn.2.1, lt_len.mp hj, hn.2.2.2⟩

theorem not_false {b : Bool} (h : (!b) = true) : b = false := by simpa using h
theorem not_true {b : Bool} (h : ¬ (!b) = true) : b = true := by simpa using h
end arr

attribute [local irreducible] ArrOut ArrIn Inv Good rest V E Arr comma in
set_option maxHeartbeats 1000000 in
theorem array_step (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576)
    (IA : ∀ j : Int64, i.toInt ≤ j.toInt → j.toInt ≤ s.data.size → ⦃ True ⦄ validany s j ⦃ Good s j (V (rest s j)) ⦄) :
    ⦃ True ⦄ validarray s i ⦃ Good s i (Arr (rest s i)) ⦄ := by
  unfold validarray
  simp only []
  simp only [swapB (J := fun x0 d x => ArrIn s x0.1 d x.1 x.2.2)]
  rw [swapB (J := fun x0 d x => ArrOut s i d x.1 x.2.2)]
  vcgen [IA, validcomma_spec]
  tidy
  case vc1 => exact ArrOut.of (Inv.init h)
  case vc2 => rename_i hO _ _ hr; exact Inv.good hO.done hr
  case vc3 => rename_i hO hr; exact Inv.fall hO.done hr
  case vc4 => rename_i hj hO; have := ArrOut.lo hO h0 hj; omega
  case vc5 => rename_i hj hO; exact lt_len.mp hj
  case vc6 => rename_i hj _ hw hO; exact less ⟨hO.1, hO.2.inv hj⟩ h0 hj hs
  case vc7 => rename_i hj _ hw hO; exact ArrOut.of (Inv.step (hO.2.inv hj) h0 hs hj hw Arr_step)
  case vc8 =>
    rename_i hj _ hw h1 hO
    have hl := ArrOut.lo hO h0 hj
    have e := succ hl.2.2.1 (by omega)
    refine ArrOut.of (Inv.out (hO.2.inv hj) (Good.yes ?_ (by omega) (by omega)))
    rw [Arr, head hl.2.2.1 hj hs hw]
    exact ite_eq_left h1
  case vc9 =>
    rename_i hj _ hw h1 hO
    have hl := ArrOut.lo hO h0 hj
    exact ArrIn.init (by omega) hl.1
  case vc10 =>
    rename_i hj _ hw h1 _ _ _ hA hr hO
    have hl := ArrOut.lo hO h0 hj
    obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.mp hr
    refine ArrOut.of (Inv.out (hO.2.inv hj) ?_)
    rw [Arr_elems hl.2.2.1 hj hs hw h1]
    exact (Inv.good hA.inv rfl).mono hl.2.1
  case vc11 =>
    rename_i hj _ hw h1 _ _ _ hA hr hO
    have hl := ArrOut.lo hO h0 hj
    obtain rfl := Option.not_isSome_iff_eq_none.mp hr
    have hh := hA.hi
    rw [succ (by omega) (by omega)]; omega
  case vc12 =>
    rename_i hj _ hw h1 _ _ _ hA hr hO
    have hl := ArrOut.lo hO h0 hj
    obtain rfl := Option.not_isSome_iff_eq_none.mp hr
    have hh := hA.hi
    refine ArrOut.past (by rw [succ (by omega) (by omega)]; omega) ?_
    rw [← hl.2.2.2.2, Arr_elems hl.2.2.1 hj hs hw h1]
    exact (Inv.fall (j' := 0) hA.inv rfl).bad
  all_goals
    rename _ ∧ ArrOut _ _ _ _ _ => hO
    try rename _ ∧ ArrIn _ _ _ _ _ => hA
  case vc13 =>
    rename_i hj2 _ _ _ hG hb
    obtain rfl := not_false hb
    exact ArrIn.out hA.2 (Good.no (E_noValue hG))
  case vc14 =>
    rename_i hj2 _ _ _ hG hb _ _ hC hb2
    obtain rfl := not_true hb
    obtain rfl := not_false hb2
    exact ArrIn.out hA.2 (Good.no (E_noComma hG hC))
  case vc36 => rename_i hj2; exact ArrIn.stop hA.2 hj2
  case vc37 => rename_i hj; exact ArrOut.stop hO.2 hj h
  case vc23 =>
    rename_i hj _ hw h1 _ _ _ _ hj2 hlt
    have hl := ArrOut.lo hO h0 hj; have hl2 := ArrIn.lo hA hj2; omega
  case vc24 => rename_i hj2 _; have := lt_len.mp hj2; omega
  case vc25 =>
    rename_i hj _ hw h1 _ _ _ _ hj2 hlt
    have hl := ArrOut.lo hO h0 hj; have hl2 := ArrIn.lo hA hj2; omega
  all_goals try exact hs
  case vc20 =>
    rename_i hj _ hw h1 _ _ _ _ hj2 hlt _ _ hG hb
    obtain rfl := not_true hb
    have hl := ArrOut.lo hO h0 hj; have hl2 := ArrIn.lo hA hj2; have := hG.ok; omega
  case vc21 =>
    rename_i hj _ hw h1 _ _ _ _ hj2 hlt _ _ hG hb
    obtain rfl := not_true hb
    exact hG.ok.2.1
  case vc15 =>
    rename_i hj _ hw h1 _ _ _ _ hj2 hlt _ _ hG hb _ _ hC hb2
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    have hl := ArrOut.lo hO h0 hj; have hl2 := ArrIn.lo hA hj2; have := hG.ok
    have := comma_ok hs (by omega) hC; omega
  case vc16 =>
    rename_i hj _ hw h1 _ _ _ _ hj2 hlt _ _ hG hb _ _ hC hb2
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    have hl := ArrOut.lo hO h0 hj; have hl2 := ArrIn.lo hA hj2; have := hG.ok
    exact (comma_ok hs (by omega) hC).2.1
  all_goals
    rename_i hj _ hw h1 _ _ _ _ hj2 hlt _ _ hG hb _ _ hC hb2 _ h3
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    have hl := ArrOut.lo hO h0 hj; have hl2 := ArrIn.lo hA hj2; have hg := hG.ok
    have hc := comma_ok hs (by omega) hC
  case vc17 =>
    refine ArrIn.out hA.2 (Good.yes (E_end hs (by omega) hG hC h3) ?_ ?_) <;> rw [succ (by omega) (by omega)] <;> omega
  case vc18 => rw [succ (by omega) (by omega)]; omega
  case vc19 =>
    refine ArrIn.jump hA.2 ?_ ?_ (E_more hs (by omega) hG hC h3).symm <;> rw [succ (by omega) (by omega)] <;> omega

/-- The rest of an object after a value. -/
def afterValue (l : List UInt8) : Option (List UInt8) :=
  match skip l with
  | c :: r => if c = 0x7D then some r else if c = 0x2C then M r else none
  | [] => none

/-- The rest of an object after a key. -/
def afterKey (l : List UInt8) : Option (List UInt8) := ((byte 0x3A (skip l)).bind V).bind afterValue

/-- The key loop of `validobject`: `j` is the index of a quote. -/
def KeyInv (s : Slice UInt8) (i : Int64) (d : Bool) (j : Int64) (ret : Option (Int64 × Bool)) : Prop :=
  match ret with
  | some r => d = true ∧ Good s i (M (rest s i)) r
  | none => d = false ∧ i.toInt ≤ j.toInt ∧ j.toInt < s.data.size ∧ s.data[j.toInt.toNat]! = 34 ∧ M (rest s j) = M (rest s i)

/-- The loop between a comma and the next key. -/
def GapInv (s : Slice UInt8) (i : Int64) (d : Bool) (j : Int64) (ret : Option (Int64 × Bool)) (jump : Int64) : Prop :=
  match ret with
  | some r => d = true ∧ r.2 = false ∧ M (rest s i) = none
  | none => i.toInt ≤ j.toInt ∧ j.toInt ≤ s.data.size ∧ M (rest s j) = M (rest s i) ∧
      ((jump = 0 ∧ (d = true → M (rest s i) = none)) ∨ (jump = 1 ∧ d = true ∧ j.toInt < s.data.size ∧ s.data[j.toInt.toNat]! = 34))

section obj
variable {s : Slice UInt8} {i j k a b c v j' : Int64} {ret : Option (Int64 × Bool)} {m : Prop} {r : Int64 × Bool} {d : Bool} {ret' : Option (Int64 × Bool)}

theorem M_nil : M [] = none := rfl

theorem M_step (b : UInt8) (l : List UInt8) (h : wsByte b = true) : M (b :: l) = M l := by
  rw [← JSON.M_skip, skip, ite_eq_left h, JSON.M_skip]

theorem Obj_step (b : UInt8) (l : List UInt8) (h : wsByte b = true) : Obj (b :: l) = Obj l := by
  rw [Obj, skip, ite_eq_left h]; rfl

theorem Obj_nil : Obj [] = none := rfl

theorem M_quote (h0 : 0 ≤ j.toInt) (hj : j.toInt < s.data.size) (hs : s.data.size ≤ 1048576) (hq : s.data[j.toInt.toNat]! = 34) :
    M (rest s j) = (pChars (rest s (j + 1))).bind afterKey := by
  rw [JSON.M_eq, rest_cons h0 hj hs, show s.at! j.toInt.toNat = 34 from hq]; rfl

/-- Not a quote where a key must start. -/
theorem M_other (h0 : 0 ≤ j.toInt) (hj : j < s.len) (hs : s.data.size ≤ 1048576)
    (hw : ¬ (s.data[j.toInt.toNat]! = 32 ∨ s.data[j.toInt.toNat]! = 9 ∨ s.data[j.toInt.toNat]! = 10 ∨ s.data[j.toInt.toNat]! = 13))
    (hq : ¬ s.data[j.toInt.toNat]! = 34) : M (rest s j) = none := by
  rw [JSON.M_eq, head h0 hj hs hw, byte]
  rw [ite_eq_right hq]; rfl

theorem Obj_end (h0 : 0 ≤ j.toInt) (hj : j < s.len) (hs : s.data.size ≤ 1048576)
    (hw : ¬ (s.data[j.toInt.toNat]! = 32 ∨ s.data[j.toInt.toNat]! = 9 ∨ s.data[j.toInt.toNat]! = 10 ∨ s.data[j.toInt.toNat]! = 13))
    (hq : s.data[j.toInt.toNat]! = 125) : Obj (rest s j) = some (rest s (j + 1)) := by
  rw [Obj, head h0 hj hs hw]; exact ite_eq_left hq

theorem Obj_members (h0 : 0 ≤ j.toInt) (hj : j < s.len) (hs : s.data.size ≤ 1048576)
    (hw : ¬ (s.data[j.toInt.toNat]! = 32 ∨ s.data[j.toInt.toNat]! = 9 ∨ s.data[j.toInt.toNat]! = 10 ∨ s.data[j.toInt.toNat]! = 13))
    (hq : ¬ s.data[j.toInt.toNat]! = 125) : Obj (rest s j) = M (rest s j) := by
  rw [Obj, head h0 hj hs hw]
  dsimp only
  rw [ite_eq_right hq]
  exact congrArg M (rest_cons h0 (lt_len.mp hj) hs).symm

theorem KeyInv.at {n : Prop} {i0 : Int64} (hI : m ∧ Inv s Obj i0 false i ret) (h0 : 0 ≤ i0.toInt) (h : n ∧ KeyInv s i false j ret') :
    ret' = none ∧ i0.toInt ≤ i.toInt ∧ 0 ≤ i.toInt ∧ i.toInt ≤ j.toInt ∧ j.toInt < s.data.size ∧ s.data[j.toInt.toNat]! = 34 ∧
      M (rest s j) = M (rest s i) := by
  have hn := hI.2.none
  obtain ⟨_, h⟩ := h
  cases ret' with
  | some r => exact absurd h.1 (by decide)
  | none => exact ⟨rfl, hn.2.1, by omega, h.2⟩

theorem KeyInv.init (h : j.toInt < s.data.size) (hq : s.data[j.toInt.toNat]! = 34) (hr : ret = none) : KeyInv s j false j ret := by
  subst hr; exact ⟨rfl, Int.le_refl _, h, hq, rfl⟩

theorem KeyInv.out (h : M (rest s j) = M (rest s i)) (hi : i.toInt ≤ j.toInt) (hg : Good s j (M (rest s j)) r) :
    KeyInv s i true j' (some r) := ⟨rfl, h ▸ hg.mono hi⟩

theorem KeyInv.done (h : KeyInv s i true j ret) : ∃ r, ret = some r ∧ Good s i (M (rest s i)) r := by
  cases ret with
  | none => exact absurd h.1 (by decide)
  | some r => exact ⟨r, rfl, h.2⟩

theorem KeyInv.next (hr : ret = none) (h1 : i.toInt ≤ j.toInt) (h2 : j.toInt < s.data.size) (h3 : s.data[j.toInt.toNat]! = 34)
    (h4 : M (rest s j) = M (rest s i)) : KeyInv s i false j ret := by subst hr; exact ⟨rfl, h1, h2, h3, h4⟩

/-- The four calls for one member. -/
structure Member (s : Slice UInt8) (j a b v : Int64) : Prop where
  start : 0 ≤ j.toInt
  lt : j.toInt < s.data.size
  quote : s.data[j.toInt.toNat]! = 34
  key : Good s (j + 1) (pChars (rest s (j + 1))) (a, true)
  colon : Good s a (byte 58 (skip (rest s a))) (b, true)
  value : Good s b (V (rest s b)) (v, true)

theorem M_noKey (h0 : 0 ≤ j.toInt) (hj : j.toInt < s.data.size) (hs : s.data.size ≤ 1048576) (hq : s.data[j.toInt.toNat]! = 34)
    (h1 : Good s (j + 1) (pChars (rest s (j + 1))) (a, false)) : M (rest s j) = none := by
  rw [M_quote h0 hj hs hq, h1.bad]; rfl

theorem M_noColon (h0 : 0 ≤ j.toInt) (hj : j.toInt < s.data.size) (hs : s.data.size ≤ 1048576) (hq : s.data[j.toInt.toNat]! = 34)
    (h1 : Good s (j + 1) (pChars (rest s (j + 1))) (a, true)) (h2 : Good s a (byte 58 (skip (rest s a))) (b, false)) :
    M (rest s j) = none := by
  rw [M_quote h0 hj hs hq, h1.ok.2.2, Option.bind_some, afterKey]
  rw [show byte 0x3A (skip (rest s a)) = none from h2.bad]; rfl

theorem M_noValue (h0 : 0 ≤ j.toInt) (hj : j.toInt < s.data.size) (hs : s.data.size ≤ 1048576) (hq : s.data[j.toInt.toNat]! = 34)
    (h1 : Good s (j + 1) (pChars (rest s (j + 1))) (a, true)) (h2 : Good s a (byte 58 (skip (rest s a))) (b, true))
    (h3 : Good s b (V (rest s b)) (v, false)) : M (rest s j) = none := by
  rw [M_quote h0 hj hs hq, h1.ok.2.2, Option.bind_some, afterKey]
  rw [show byte 0x3A (skip (rest s a)) = some (rest s b) from h2.ok.2.2, Option.bind_some, h3.bad]; rfl

theorem Member.eq (h : Member s j a b v) (hs : s.data.size ≤ 1048576) : M (rest s j) = afterValue (rest s v) := by
  rw [M_quote h.start h.lt hs h.quote, h.key.ok.2.2, Option.bind_some, afterKey]
  rw [show byte 0x3A (skip (rest s a)) = some (rest s b) from h.colon.ok.2.2, Option.bind_some, h.value.ok.2.2]; rfl

theorem Member.le (h : Member s j a b v) (hs : s.data.size ≤ 1048576) : j.toInt < v.toInt := by
  have h0 := h.start
  have h1 := h.lt
  have e := succ (i := j) (by omega) (by omega)
  have := h.key.ok; have := h.colon.ok; have := h.value.ok
  omega

theorem afterValue_bad (h : Good s v (comma 125 (rest s v)) (k, false)) : afterValue (rest s v) = none := by
  rw [afterValue]
  cases hc : skip (rest s v) with
  | nil => rfl
  | cons c t =>
    have := comma_bad h c t hc
    dsimp only
    rw [ite_eq_right this.1, ite_eq_right this.2]

theorem afterValue_end (hs : s.data.size ≤ 1048576) (h0 : 0 ≤ v.toInt) (h : Good s v (comma 125 (rest s v)) (k, true))
    (h3 : s.data[k.toInt.toNat]! = 125) : afterValue (rest s v) = some (rest s (k + 1)) := by
  rw [afterValue, (comma_ok hs h0 h).2.2.1]
  exact ite_eq_left h3

theorem afterValue_more (hs : s.data.size ≤ 1048576) (h0 : 0 ≤ v.toInt) (h : Good s v (comma 125 (rest s v)) (k, true))
    (h3 : ¬ s.data[k.toInt.toNat]! = 125) : afterValue (rest s v) = M (rest s (k + 1)) := by
  have hc := comma_ok hs h0 h
  rw [afterValue, hc.2.2.1]
  dsimp only
  rw [ite_eq_right h3, ite_eq_left (hc.2.2.2.resolve_right h3)]

theorem GapInv.init (h : j.toInt ≤ s.data.size) (hr : ret = none) : GapInv s j false j ret 0 := by
  subst hr; exact ⟨Int.le_refl _, h, rfl, .inl ⟨rfl, by simp⟩⟩

theorem GapInv.at (h : GapInv s i false j ret k) :
    ret = none ∧ i.toInt ≤ j.toInt ∧ j.toInt ≤ s.data.size ∧ M (rest s j) = M (rest s i) ∧ k = 0 := by
  cases ret with
  | some r => exact absurd h.1 (by decide)
  | none =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    rcases h4 with h4 | h4
    · exact ⟨rfl, h1, h2, h3, h4.1⟩
    · exact absurd h4.2.1 (by decide)

theorem GapInv.step (h : GapInv s i false j ret k) (h0 : 0 ≤ i.toInt) (hs : s.data.size ≤ 1048576) (hj : j < s.len)
    (hw : s.data[j.toInt.toNat]! = 32 ∨ s.data[j.toInt.toNat]! = 9 ∨ s.data[j.toInt.toNat]! = 10 ∨ s.data[j.toInt.toNat]! = 13) :
    GapInv s i false (j + 1) ret k := by
  obtain ⟨rfl, h1, h2, h3, rfl⟩ := h.at
  have hj := lt_len.mp hj
  have e := succ (i := j) (by omega) (by omega)
  refine ⟨by omega, by omega, ?_, .inl ⟨rfl, by simp⟩⟩
  rw [← h3, rest_cons (i := j) (by omega) hj hs]
  exact (M_step _ _ (ws_iff.mp hw)).symm

theorem GapInv.key (h : GapInv s i false j ret k) (hj : j < s.len) (hq : s.data[j.toInt.toNat]! = 34) : GapInv s i true j ret 1 := by
  obtain ⟨rfl, h1, h2, h3, rfl⟩ := h.at
  exact ⟨h1, h2, h3, .inr ⟨rfl, rfl, lt_len.mp hj, hq⟩⟩

theorem GapInv.other (h : GapInv s i false j ret k) (h0 : 0 ≤ i.toInt) (hs : s.data.size ≤ 1048576) (hj : j < s.len)
    (hw : ¬ (s.data[j.toInt.toNat]! = 32 ∨ s.data[j.toInt.toNat]! = 9 ∨ s.data[j.toInt.toNat]! = 10 ∨ s.data[j.toInt.toNat]! = 13))
    (hq : ¬ s.data[j.toInt.toNat]! = 34) : GapInv s i true j (some (j', false)) k := by
  obtain ⟨rfl, h1, h2, h3, rfl⟩ := h.at
  exact ⟨rfl, rfl, h3 ▸ M_other (by omega) hj hs hw hq⟩

theorem GapInv.stop (h : GapInv s i false j ret k) (hj : ¬ j < s.len) : GapInv s i true j ret k := by
  obtain ⟨rfl, h1, h2, h3, rfl⟩ := h.at
  have hj := mt lt_len.mpr hj
  exact ⟨h1, h2, h3, .inl ⟨rfl, fun _ => by rw [← h3, rest_nil (by omega)]; rfl⟩⟩

theorem GapInv.failed (h : GapInv s i true j ret k) (hr : ret.isSome = true) : ∃ x, ret = some (x, false) ∧ M (rest s i) = none := by
  obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨x, b⟩ := r
  obtain ⟨_, h1, h2⟩ := h
  dsimp only at h1; subst h1
  exact ⟨x, rfl, h2⟩

theorem GapInv.found (h : GapInv s i true j ret k) (hr : ¬ ret.isSome = true) (hk : k = 1) :
    ret = none ∧ i.toInt ≤ j.toInt ∧ j.toInt < s.data.size ∧ s.data[j.toInt.toNat]! = 34 ∧ M (rest s j) = M (rest s i) := by
  obtain rfl := Option.not_isSome_iff_eq_none.mp hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases h4 with h4 | h4
  · exact absurd (h4.1.symm.trans hk) (by decide)
  · exact ⟨rfl, h1, h4.2.2.1, h4.2.2.2, h3⟩

theorem GapInv.end (h : GapInv s i true j ret k) (hr : ¬ ret.isSome = true) (hk : ¬ k = 1) : M (rest s i) = none := by
  obtain rfl := Option.not_isSome_iff_eq_none.mp hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases h4 with h4 | h4
  · exact h4.2 rfl
  · exact absurd h4.1 hk
end obj

attribute [local irreducible] KeyInv GapInv Inv Good rest V M Obj comma byte pChars in
set_option maxHeartbeats 1000000 in
theorem object_step (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576)
    (IA : ∀ j : Int64, i.toInt ≤ j.toInt → j.toInt ≤ s.data.size → ⦃ True ⦄ validany s j ⦃ Good s j (V (rest s j)) ⦄) :
    ⦃ True ⦄ validobject s i ⦃ Good s i (Obj (rest s i)) ⦄ := by
  unfold validobject
  simp only []
  simp only [swap3 (J := fun x0 d x => GapInv s x0.1 d x.1 x.2.1 x.2.2)]
  simp only [swapB (J := fun x0 d x => KeyInv s x0.1 d x.1 x.2.2)]
  rw [swapB (J := fun x0 d x => Inv s Obj i d x.1 x.2.2)]
  vcgen [IA, validcomma_spec, validstring_spec, validcolon_spec]
  tidy
  case vc1 => exact Inv.init h
  case vc2 => rename_i hI _ _ hr; exact Inv.good hI hr
  case vc3 => rename_i hI hr; exact Inv.fall hI hr
  case vc4 => rename_i hj hI; exact Inv.lo hI h0
  case vc5 => rename_i hj hI; exact lt_len.mp hj
  case vc6 => rename_i hj _ hw hI; exact less hI h0 hj hs
  case vc7 => rename_i hj _ hw hI; exact Inv.step hI.2 h0 hs hj hw Obj_step
  case vc8 =>
    rename_i hj _ hw h1 hI
    have hl := lt_len.mp hj
    have hp := Inv.lo hI h0
    have hn := hI.2.none
    have e := succ hp (by omega)
    exact Inv.out hI.2 (Good.yes (Obj_end hp hj hs hw h1) (by omega) (by omega))
  case vc9 => rename_i hj _ hw _ h1 hI; exact KeyInv.init (lt_len.mp hj) h1 hI.2.none.1
  case vc64 =>
    rename_i hj _ hw h1 h2 hI
    exact Inv.out hI.2 (Good.no ((Obj_members (Inv.lo hI h0) hj hs hw h1).trans (M_other (Inv.lo hI h0) hj hs hw h2)))
  case vc65 => rename_i hj hI; exact Inv.stop hI.2 hj Obj_nil
  case vc10 =>
    rename_i hj _ hw h1 h2 _ _ _ hK hr hI
    obtain ⟨r, rfl, hg⟩ := hK.done
    exact Inv.out hI.2 ((Obj_members (Inv.lo hI h0) hj hs hw h1) ▸ hg.mono hI.2.none.2.1)
  case vc11 => rename_i hj _ hw h1 h2 _ _ _ hK hr hI; obtain ⟨r, rfl, hg⟩ := hK.done; exact absurd rfl hr
  case vc12 => rename_i hj _ hw h1 h2 _ _ _ hK hr hI; obtain ⟨r, rfl, hg⟩ := hK.done; exact absurd rfl hr
  all_goals try exact hs
  all_goals
    rename _ ∧ Inv _ _ _ _ _ _ => hI
    rename _ ∧ KeyInv _ _ _ _ _ => hK
    have hk := KeyInv.at hI h0 hK
    have e := succ (Int.le_trans hk.2.2.1 hk.2.2.2.1) (by omega)
  case vc61 | vc62 => omega
  all_goals
    rename Good _ _ (pChars _) _ => hS
  all_goals have hj0 := Int.le_trans hk.2.2.1 hk.2.2.2.1
  all_goals obtain ⟨hrn, hi1, hi2, hi3, hlt', hq, hMe⟩ := hk
  case vc13 =>
    rename_i hb
    obtain rfl := not_false hb
    exact KeyInv.out hMe hi3 (Good.no (M_noKey hj0 hlt' hs hq hS))
  case vc58 => rename_i hb; obtain rfl := not_true hb; have := hS.ok; omega
  case vc59 => rename_i hb; obtain rfl := not_true hb; exact hS.ok.2.1
  case vc14 =>
    rename_i hb _ _ hC hb2
    obtain rfl := not_true hb
    obtain rfl := not_false hb2
    exact KeyInv.out hMe hi3 (Good.no (M_noColon hj0 hlt' hs hq hS hC))
  case vc35 | vc37 =>
    rename_i hb _ _ hC hb2 hlt
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    have := hS.ok; have := hC.ok; omega
  case vc36 =>
    rename_i hb _ _ hC hb2 hlt
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    exact hC.ok.2.1
  case vc15 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_false hb3
    exact KeyInv.out hMe hi3 (Good.no (M_noValue hj0 hlt' hs hq hS hC hV))
  case vc32 | vc33 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have := hS.ok; have := hC.ok; have := hV.ok; omega
  case vc16 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_false hb4
    exact KeyInv.out hMe hi3 (Good.no ((hm.eq hs).trans (afterValue_bad hM)))
  case vc17 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    omega
  case vc18 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    exact hc.2.1
  case vc19 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    exact KeyInv.out hMe hi3 (Good.yes ((hm.eq hs).trans (afterValue_end hs (by omega) hM h3)) (by omega) (by omega))
  case vc20 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    exact GapInv.init (by omega) hrn
  case vc21 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3 _ _ _ hG hr
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    have hx := (hm.eq hs).trans (afterValue_more hs (by omega) hM h3)
    obtain ⟨x, rfl, h4⟩ := hG.failed hr
    exact KeyInv.out hMe hi3 (Good.no (hx.trans h4))
  case vc22 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3 _ _ _ hG hr hj1
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    have h4 := hG.found hr hj1
    omega
  case vc23 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3 _ _ _ hG hr hj1
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    have hx := (hm.eq hs).trans (afterValue_more hs (by omega) hM h3)
    obtain ⟨h4, h5, h6, h7, h8⟩ := hG.found hr hj1
    exact KeyInv.next h4 (by omega) h6 h7 (h8.trans (hx.symm.trans hMe))
  case vc24 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3 _ _ _ hG hr hj1
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    have hx := (hm.eq hs).trans (afterValue_more hs (by omega) hM h3)
    exact KeyInv.out hMe hi3 (Good.no (hx.trans (hG.end hr hj1)))
  case vc25 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3 _ _ _ _ hjj hG
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    have := hG.2.at
    omega
  case vc26 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3 _ _ _ _ hjj hG
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    exact lt_len.mp hjj
  case vc27 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3 _ _ _ _ hjj _ hw hG
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    have h4 := hG.2.at
    have h5 := lt_len.mp hjj
    rw [succ (by omega) (by omega)]; omega
  case vc28 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3 _ _ _ _ hjj _ hw hG
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    exact GapInv.step hG.2 (by omega) hs hjj hw
  case vc29 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3 _ _ _ _ hjj _ hw h4 hG
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    exact GapInv.key hG.2 hjj h4
  case vc30 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3 _ _ _ _ hjj _ hw h4 hG
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    exact GapInv.other hG.2 (by omega) hs hjj hw h4
  case vc31 =>
    rename_i hb _ _ hC hb2 hlt _ _ hV hb3 _ _ hM hb4 _ h3 _ _ _ _ hjj hG
    obtain rfl := not_true hb
    obtain rfl := not_true hb2
    obtain rfl := not_true hb3
    have hm : Member s _ _ _ _ := ⟨hj0, hlt', hq, hS, hC, hV⟩
    have hv := hm.le hs
    obtain rfl := not_true hb4
    have hc := comma_ok hs (by omega) hM
    have e2 := succ (Int.le_trans (by omega) hc.1) (by omega)
    exact GapInv.stop hG.2 hjj

theorem any_below (s : Slice UInt8) (hs : s.data.size ≤ 1048576) (n : Nat) : ∀ i : Int64, 0 ≤ i.toInt → i.toInt ≤ s.data.size →
    ((s.data.size : Int) - i.toInt).toNat < n → ⦃ True ⦄ validany s i ⦃ Good s i (V (rest s i)) ⦄ := by
  induction n with
  | zero => intro i _ _ h; omega
  | succ n ih =>
    intro i h0 h hn
    exact any_step s i h0 h hs
      (fun j h1 h2 => object_step s j (by omega) h2 hs (fun k h3 h4 => ih k (by omega) h4 (by omega)))
      (fun j h1 h2 => array_step s j (by omega) h2 hs (fun k h3 h4 => ih k (by omega) h4 (by omega)))

theorem validany_spec (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ validany s i ⦃ Good s i (V (rest s i)) ⦄ := any_below s hs _ i h0 h (Nat.lt_succ_self _)

/-- White space to the end. -/
def tail (l : List UInt8) : Option (List UInt8) := if skip l = [] then some [] else none

/-- A text: a value and white space. -/
def txt (l : List UInt8) : Option (List UInt8) := (V l).bind tail

theorem txt_iff (l : List UInt8) : (∃ r, txt l = some r) ↔ JSON.Text l := by
  rw [JSON.text_iff, txt]
  cases V l with
  | none => simp
  | some r =>
    simp only [Option.bind_some, tail]
    by_cases h : skip r = [] <;> simp [h]

theorem txt_step (b : UInt8) (l : List UInt8) (h : wsByte b = true) : txt (b :: l) = txt l := by
  rw [txt, V_step b l h]; rfl
theorem txt_nil : txt [] = none := rfl
theorem tail_step (b : UInt8) (l : List UInt8) (h : wsByte b = true) : tail (b :: l) = tail l := by
  rw [tail, skip, ite_eq_left h]; rfl

/-- The last loop of `validpayload`: only white space is left. -/
def TailInv (s : Slice UInt8) (i : Int64) (d : Bool) (j : Int64) (ret : Option (Int64 × Bool)) : Prop :=
  match ret with
  | some r => d = true ∧ r.2 = false ∧ tail (rest s i) = none
  | none => i.toInt ≤ j.toInt ∧ j.toInt ≤ s.data.size ∧ tail (rest s j) = tail (rest s i) ∧ (d = true → rest s j = [] ∧ tail (rest s i) = some [])

theorem swapS (l : Lean.Loop) (init : Int64 × Option (Int64 × Bool))
    (f : Unit → _ → GoM (ForInStep _)) (I : Bool → _ → Prop) (J : _ → Bool → _ → Prop) (m : _ → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk (J init)) m := rfl

theorem txt_none {s : Slice UInt8} {i : Int64} (h : V (rest s i) = none) : txt (rest s i) = none := by rw [txt, h]; rfl
theorem txt_some {s : Slice UInt8} {i j : Int64} (h : Good s i (V (rest s i)) (j, true)) : txt (rest s i) = tail (rest s j) := by rw [txt, h.ok.2.2]; rfl

section pay
variable {s : Slice UInt8} {i j j' : Int64} {ret : Option (Int64 × Bool)}

theorem TailInv.init (h : i.toInt ≤ s.data.size) (hr : ret = none) : TailInv s i false i ret := by
  subst hr; exact ⟨Int.le_refl _, h, rfl, by simp⟩

theorem TailInv.at (h : TailInv s i false j ret) : ret = none ∧ i.toInt ≤ j.toInt ∧ j.toInt ≤ s.data.size ∧ tail (rest s j) = tail (rest s i) := by
  cases ret with
  | some r => exact absurd h.1 (by decide)
  | none => exact ⟨rfl, h.1, h.2.1, h.2.2.1⟩

theorem TailInv.step (h : TailInv s i false j ret) (h0 : 0 ≤ i.toInt) (hs : s.data.size ≤ 1048576) (hj : j < s.len)
    (hw : s.data[j.toInt.toNat]! = 32 ∨ s.data[j.toInt.toNat]! = 9 ∨ s.data[j.toInt.toNat]! = 10 ∨ s.data[j.toInt.toNat]! = 13) :
    TailInv s i false (j + 1) ret := by
  obtain ⟨rfl, h1, h2, h3⟩ := h.at
  have hj := lt_len.mp hj
  have e := succ (i := j) (by omega) (by omega)
  refine ⟨by omega, by omega, ?_, by simp⟩
  rw [← h3, rest_cons (i := j) (by omega) hj hs]
  exact (tail_step _ _ (ws_iff.mp hw)).symm

theorem TailInv.other (h : TailInv s i false j ret) (h0 : 0 ≤ i.toInt) (hs : s.data.size ≤ 1048576) (hj : j < s.len)
    (hw : ¬ (s.data[j.toInt.toNat]! = 32 ∨ s.data[j.toInt.toNat]! = 9 ∨ s.data[j.toInt.toNat]! = 10 ∨ s.data[j.toInt.toNat]! = 13)) :
    TailInv s i true j (some (j', false)) := by
  obtain ⟨rfl, h1, h2, h3⟩ := h.at
  refine ⟨rfl, rfl, ?_⟩
  rw [← h3, tail, head (by omega) hj hs hw]
  exact ite_eq_right (by simp)

theorem TailInv.stop (h : TailInv s i false j ret) (hj : ¬ j < s.len) : TailInv s i true j ret := by
  obtain ⟨rfl, h1, h2, h3⟩ := h.at
  have hj := mt lt_len.mpr hj
  have hn : rest s j = [] := rest_nil (by omega)
  exact ⟨h1, h2, h3, fun _ => ⟨hn, by rw [← h3, hn]; rfl⟩⟩

theorem TailInv.failed (h : TailInv s i true j ret) (hr : ret.isSome = true) : ∃ x, ret = some (x, false) ∧ tail (rest s i) = none := by
  obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨x, b⟩ := r
  obtain ⟨_, h1, h2⟩ := h
  dsimp only at h1; subst h1
  exact ⟨x, rfl, h2⟩

theorem TailInv.done (h : TailInv s i true j ret) (hr : ¬ ret.isSome = true) :
    i.toInt ≤ j.toInt ∧ j.toInt ≤ s.data.size ∧ tail (rest s i) = some (rest s j) := by
  obtain rfl := Option.not_isSome_iff_eq_none.mp hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, by rw [(h4 rfl).1]; exact (h4 rfl).2⟩
end pay

attribute [local irreducible] TailInv Inv Good rest V txt tail in
set_option maxHeartbeats 1000000 in
theorem validpayload_spec (s : Slice UInt8) (i : Int64) (h0 : 0 ≤ i.toInt) (h : i.toInt ≤ s.data.size) (hs : s.data.size ≤ 1048576) :
    ⦃ True ⦄ validpayload s i ⦃ Good s i (txt (rest s i)) ⦄ := by
  unfold validpayload
  simp only []
  simp only [swapS (J := fun x0 d x => TailInv s x0.1 d x.1 x.2)]
  rw [swapB (J := fun x0 d x => Inv s txt i d x.1 x.2.2)]
  vcgen [validany_spec]
  tidy
  case vc1 => exact Inv.init h
  case vc2 => rename_i hI _ _ hr; exact Inv.good hI hr
  case vc3 => rename_i hI hr; exact Inv.fall hI hr
  all_goals try exact hs
  all_goals
    rename _ ∧ Inv _ _ _ _ _ _ => hI
    have hp := Inv.lo hI h0
    have hn := hI.2.none
  case vc4 | vc18 => exact hp
  case vc5 => rename_i hj; exact lt_len.mp hj
  case vc19 => exact hn.2.2.1
  case vc6 => rename_i hj _ hw; exact less hI h0 hj hs
  case vc7 => rename_i hj _ hw; exact Inv.step hI.2 h0 hs hj hw txt_step
  case vc8 => rename_i hj _ hw _ _ hG hb; obtain rfl := not_false hb; exact Inv.out hI.2 (Good.no (txt_none hG.bad))
  case vc9 =>
    rename_i hj _ hw _ _ hG hb
    obtain rfl := not_true hb
    exact TailInv.init hG.ok.2.1 hn.1
  case vc10 =>
    rename_i hj _ hw _ _ hG hb _ _ hT hr
    obtain rfl := not_true hb
    obtain ⟨x, rfl, h2⟩ := hT.failed hr
    exact Inv.out hI.2 (Good.no ((txt_some hG).trans h2))
  case vc11 =>
    rename_i hj _ hw _ _ hG hb _ _ hT hr
    obtain rfl := not_true hb
    obtain ⟨h1, h2, h3⟩ := hT.done hr
    have := hG.ok
    exact Inv.out hI.2 (Good.yes ((txt_some hG).trans h3) (by omega) h2)
  case vc21 => rename_i hj; exact Inv.stop hI.2 hj txt_nil
  case vc12 =>
    rename_i hj _ hw _ _ hG hb _ _ _ hj2 hT
    obtain rfl := not_true hb
    have := hG.ok; have := hT.2.at; omega
  case vc13 => rename_i hj2 hT; exact lt_len.mp hj2
  case vc14 =>
    rename_i hj _ hw _ _ hG hb _ _ _ hj2 _ hw2 hT
    obtain rfl := not_true hb
    have := hG.ok; have := hT.2.at; have := lt_len.mp hj2
    rw [succ (by omega) (by omega)]; omega
  case vc15 =>
    rename_i hj _ hw _ _ hG hb _ _ _ hj2 _ hw2 hT
    obtain rfl := not_true hb
    have := hG.ok
    exact TailInv.step hT.2 (by omega) hs hj2 hw2
  case vc16 =>
    rename_i hj _ hw _ _ hG hb _ _ _ hj2 _ hw2 hT
    obtain rfl := not_true hb
    have := hG.ok
    exact TailInv.other hT.2 (by omega) hs hj2 hw2
  case vc17 => rename_i hj2 hT; exact TailInv.stop hT.2 hj2

/-- The whole function: it gives true for the texts of the grammar. -/
theorem ValidBytes_spec (json : Slice UInt8) (h : json.data.size ≤ 1048576) :
    ⦃ True ⦄ ValidBytes json ⦃ fun b => b = true ↔ JSON.Text json.data.toList ⦄ := by
  unfold ValidBytes
  simp only []
  vcgen [validpayload_spec]
  tidy
  case vc1 =>
    rename_i j b hG
    have e : rest json 0 = json.data.toList := rfl
    rw [e] at hG
    rw [← txt_iff]
    cases b with
    | true => exact ⟨fun _ => ⟨_, hG.ok.2.2⟩, fun _ => rfl⟩
    | false => exact ⟨fun h => (by cases h), fun ⟨r, hr⟩ => (by rw [hG.bad] at hr; cases hr)⟩
  case vc2 => exact Int.le_refl _
  case vc3 => exact Int.natCast_nonneg _
  case vc4 => exact h

/-! ## The headline theorems -/

/-- For an input of at most 1 MB (2^20 bytes), `ValidBytes` returns: it does
not panic and it ends. It gives true if and only if the input is a JSON text by
the grammar of RFC 8259, `JSON.Text`. -/
theorem ValidBytes_iff (json : Slice UInt8) (h : json.data.size ≤ 2 ^ 20) :
    ∃ b, ValidBytes json = .ok b ∧ (b = true ↔ JSON.Text json.data.toList) :=
  GoM.ok_of_triple (ValidBytes_spec json h) trivial

/-! ## The contracts -/

theorem weaken {α : Type} {P : Prop} {x : GoM α} {Q : α → Prop} (h : P → ⦃ True ⦄ x ⦃ Q ⦄) : ⦃ P ⦄ x ⦃ fun _ => True ⦄ := by
  apply Std.triple_of
  intro hp
  obtain ⟨r, hr, _⟩ := GoM.ok_of_triple (h hp) trivial
  exact ⟨r, hr, trivial⟩

theorem small {s : Slice UInt8} (h : (s.size : Int) ≤ 1048576) : s.data.size ≤ 1048576 := Int.ofNat_le.mp h

theorem «Type».String.correct : «Type».String.spec := by
  intro t
  go_verify [«Type».String]
go_spec «Type».String.correct

theorem Result.Bool'.correct : Result.Bool'.spec := by
  intro t
  go_verify [Result.Bool']
go_spec Result.Bool'.correct

theorem f2i.correct : f2i.spec := by
  intro f
  go_verify [f2i]
go_spec f2i.correct

theorem safeInt.correct : safeInt.spec := by
  intro f
  go_verify [safeInt]
go_spec safeInt.correct

theorem f2u.correct : f2u.spec := by
  intro f
  go_verify [f2u]
go_spec f2u.correct

theorem Result.Float'.correct : Result.Float'.spec := by
  intro t
  go_verify [Result.Float']
go_spec Result.Float'.correct

theorem Result.IsArray.correct : Result.IsArray.spec := by
  intro t
  go_verify [Result.IsArray]
go_spec Result.IsArray.correct

theorem runeit.correct : runeit.spec := by
  intro json
  go_verify [runeit]
go_spec runeit.correct

theorem Result.IsObject.correct : Result.IsObject.spec := by
  intro t
  go_verify [Result.IsObject]
go_spec Result.IsObject.correct

theorem Result.IsBool.correct : Result.IsBool.spec := by
  intro t
  go_verify [Result.IsBool]
go_spec Result.IsBool.correct

theorem Result.Exists.correct : Result.Exists.spec := by
  intro t
  go_verify [Result.Exists]
go_spec Result.Exists.correct

theorem parseSubSelectors_pushSel.correct : parseSubSelectors_pushSel.spec := by
  intro path sels modifier colon start i
  go_verify [parseSubSelectors_pushSel]
go_spec parseSubSelectors_pushSel.correct

theorem ishex.correct : ishex.spec := by
  intro c
  go_verify [ishex]
go_spec ishex.correct

theorem validstring.correct : validstring.spec := fun data i =>
  weaken fun h => validstring_spec data i h.1.1 h.1.2 (small h.2)
go_spec validstring.correct

theorem validnumber.correct : validnumber.spec := fun data i =>
  weaken fun h => validnumber_spec data i h.1.1 h.1.2 (small h.2)
go_spec validnumber.correct

theorem validtrue.correct : validtrue.spec := fun data i =>
  weaken fun h => validtrue_spec data i h.1.1 h.1.2 (small h.2)
go_spec validtrue.correct

theorem validfalse.correct : validfalse.spec := fun data i =>
  weaken fun h => validfalse_spec data i h.1.1 h.1.2 (small h.2)
go_spec validfalse.correct

theorem validnull.correct : validnull.spec := fun data i =>
  weaken fun h => validnull_spec data i h.1.1 h.1.2 (small h.2)
go_spec validnull.correct

theorem validcolon.correct : validcolon.spec := fun data i =>
  weaken fun h => validcolon_spec data i h.1.1 h.1.2 (small h.2)
go_spec validcolon.correct

theorem validcomma.correct : validcomma.spec := fun data i «end» =>
  weaken fun h => validcomma_spec data i «end» h.1.1 h.1.2 (small h.2)
go_spec validcomma.correct

theorem validany.correct : validany.spec := fun data i =>
  weaken fun h => validany_spec data i h.1.1 h.1.2 (small h.2)
go_spec validany.correct

theorem validobject.correct : validobject.spec := fun data i =>
  weaken fun h => object_step data i h.1.1 h.1.2 (small h.2)
    fun j h1 h2 => validany_spec data j (Int.le_trans h.1.1 h1) h2 (small h.2)
go_spec validobject.correct

theorem validarray.correct : validarray.spec := fun data i =>
  weaken fun h => array_step data i h.1.1 h.1.2 (small h.2)
    fun j h1 h2 => validany_spec data j (Int.le_trans h.1.1 h1) h2 (small h.2)
go_spec validarray.correct

theorem validpayload.correct : validpayload.spec := fun data i =>
  weaken fun h => validpayload_spec data i h.1.1 h.1.2 (small h.2)
go_spec validpayload.correct

theorem appendHex16.correct : appendHex16.spec := by
  intro dst x
  go_verify [appendHex16]
go_spec appendHex16.correct

theorem nullish.correct : nullish.spec := by
  intro t
  go_verify [nullish]
go_spec nullish.correct

theorem trueish.correct : trueish.spec := by
  intro t
  go_verify [trueish]
go_spec trueish.correct

theorem falseish.correct : falseish.spec := by
  intro t
  go_verify [falseish]
go_spec falseish.correct

theorem ValidBytes.correct : ValidBytes.spec := fun json =>
  weaken fun h => ValidBytes_spec json (small h)
go_spec ValidBytes.correct

theorem modThis.correct : modThis.spec := by
  intro json arg
  go_verify [modThis]
go_spec modThis.correct

theorem isSafePathKeyChar.correct : isSafePathKeyChar.spec := by
  intro c
  go_verify [isSafePathKeyChar]
go_spec isSafePathKeyChar.correct

theorem modReverse_ForEachFunc.correct : modReverse_ForEachFunc.spec := by
  intro values arg1 value
  go_verify [modReverse_ForEachFunc]
go_spec modReverse_ForEachFunc.correct

theorem modReverse_ForEachFunc2.correct : modReverse_ForEachFunc2.spec := by
  intro keyValues key value
  go_verify [modReverse_ForEachFunc2]
go_spec modReverse_ForEachFunc2.correct

theorem modKeys_ForEachFunc.correct : modKeys_ForEachFunc.spec := by
  intro obj out i key arg4
  go_verify [modKeys_ForEachFunc]
go_spec modKeys_ForEachFunc.correct

theorem modValues_ForEachFunc.correct : modValues_ForEachFunc.spec := by
  intro out i arg2 value
  go_verify [modValues_ForEachFunc]
go_spec modValues_ForEachFunc.correct

theorem modGroup_ForEachFunc4.correct : modGroup_ForEachFunc4.spec := by
  intro all key idx arg3 value
  vcgen [modGroup_ForEachFunc4]
  all_goals go_auto
  case vc13 =>
    -- After the append, all has a new empty element at idx.
    go_norm
    rename (_ ∧ ∀ k : Nat, _) => hpush
    rw [hpush.2, ite_eq_left (by omega), Slice.ofList_data_size]
    simp only [List.length_nil]
    omega
go_spec modGroup_ForEachFunc4.correct

end gjson
