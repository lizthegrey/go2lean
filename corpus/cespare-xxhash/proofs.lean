/-
Proofs of the contracts of package xxhash, built with -tags=purego, and the
headline theorem of the go2lean corpus (`corpus/cespare-xxhash`):
`Sum64_eq_xxh64`.
-/
import xxhash_gen

open Go2Lean Std.WP

/-! ## XXH64, from its specification

These definitions say what the hash is, with no use of the Go code. They were
checked line by line against the section "XXH64 Algorithm Description" of
https://github.com/Cyan4973/xxHash/blob/dev/doc/xxhash_spec.md. They are what
`Sum64_eq_xxh64` means, so a reader must compare them with that text too. -/

namespace XXH64

def prime1 : UInt64 := 0x9E3779B185EBCA87
def prime2 : UInt64 := 0xC2B2AE3D27D4EB4F
def prime3 : UInt64 := 0x165667B19E3779F9
def prime4 : UInt64 := 0x85EBCA77C2B2AE63
def prime5 : UInt64 := 0x27D4EB2F165667C5

/-- `X <<< s`: the bits of `x`, rotated left by `s`, for `0 < s < 64`. -/
def rotl (x s : UInt64) : UInt64 := (x <<< s) ||| (x >>> (64 - s))

/-- The number with these bytes, in little-endian order. -/
def le : List UInt8 → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * le l

/-- The 64-bit lane at the start of the input. -/
def lane64 (l : List UInt8) : UInt64 := UInt64.ofNat (le (l.take 8))

/-- The 32-bit lane at the start of the input, as a 64-bit number. -/
def lane32 (l : List UInt8) : UInt64 := UInt64.ofNat (le (l.take 4))

def round (acc lane : UInt64) : UInt64 := rotl (acc + lane * prime2) 31 * prime1

def mergeAccumulator (acc accN : UInt64) : UInt64 := (acc ^^^ round 0 accN) * prime1 + prime4

/-- The four accumulators. -/
structure Accs where
  acc1 : UInt64
  acc2 : UInt64
  acc3 : UInt64
  acc4 : UInt64

/-- Step 1: the initial accumulators. -/
def init (seed : UInt64) : Accs := ⟨seed + prime1 + prime2, seed + prime2, seed + 0, seed - prime1⟩

/-- Step 2, for one stripe of 32 bytes: four lanes of 8 bytes. -/
def stripe (a : Accs) (l : List UInt8) : Accs :=
  ⟨round a.acc1 (lane64 l), round a.acc2 (lane64 (l.drop 8)),
   round a.acc3 (lane64 (l.drop 16)), round a.acc4 (lane64 (l.drop 24))⟩

/-- Step 2, for `n` stripes: the accumulators, and the input that is left. -/
def stripes : Nat → Accs → List UInt8 → Accs × List UInt8
  | 0, a, l => (a, l)
  | n + 1, a, l => stripes n (stripe a l) (l.drop 32)

/-- Step 3: accumulator convergence. -/
def converge (a : Accs) : UInt64 :=
  let acc := rotl a.acc1 1 + rotl a.acc2 7 + rotl a.acc3 12 + rotl a.acc4 18
  let acc := mergeAccumulator acc a.acc1
  let acc := mergeAccumulator acc a.acc2
  let acc := mergeAccumulator acc a.acc3
  mergeAccumulator acc a.acc4

/-- Step 5, for `n` lanes of 8 bytes: the accumulator, and what is left. -/
def lanes : Nat → UInt64 → List UInt8 → UInt64 × List UInt8
  | 0, acc, l => (acc, l)
  | n + 1, acc, l => lanes n (rotl (acc ^^^ round 0 (lane64 l)) 27 * prime1 + prime4) (l.drop 8)

/-- Step 5, for one lane of 4 bytes, if there is one. -/
def lane4 (acc : UInt64) (l : List UInt8) : UInt64 × List UInt8 :=
  if 4 ≤ l.length then (rotl (acc ^^^ (lane32 l * prime1)) 23 * prime2 + prime3, l.drop 4)
  else (acc, l)

/-- Step 5, for the last bytes, one at a time. -/
def bytes (acc : UInt64) (l : List UInt8) : UInt64 :=
  l.foldl (fun acc b => rotl (acc ^^^ (UInt64.ofNat b.toNat * prime5)) 11 * prime1) acc

/-- Step 6: the final mix (avalanche). -/
def avalanche (acc : UInt64) : UInt64 :=
  let acc := acc ^^^ (acc >>> 33)
  let acc := acc * prime2
  let acc := acc ^^^ (acc >>> 29)
  let acc := acc * prime3
  acc ^^^ (acc >>> 32)

/-- Step 5 and step 6. -/
def finish (acc : UInt64) (l : List UInt8) : UInt64 :=
  let (acc, l) := lanes (l.length / 8) acc l
  let (acc, l) := lane4 acc l
  avalanche (bytes acc l)

/-- The XXH64 hash of `input`. An input of less than 32 bytes has no stripe,
and starts at step 4 with `seed + prime5`. Step 4 adds the length. -/
def xxh64 (seed : UInt64) (input : List UInt8) : UInt64 :=
  let (acc, rest) :=
    if 32 ≤ input.length then
      let (a, rest) := stripes (input.length / 32) (init seed) input
      (converge a, rest)
    else (seed + prime5, input)
  finish (acc + UInt64.ofNat input.length) rest

/-! The test vectors of the Go package (`TestAll` in `xxhash_test.go`), also
the ones with a seed. The kernel computes them. -/

def text (s : String) : List UInt8 := s.toUTF8.data.toList
def s63 : String := "Call me Ishmael. Some years ago--never mind how long precisely-"

example : xxh64 0 [] = 0xef46db3751d8e999 := by decide
example : xxh64 0 [97] = 0xd24ec4f1a98c6e5b := by decide
example : xxh64 0 [97, 115] = 0x1c330fb2d66be179 := by decide
example : xxh64 0 [97, 115, 100] = 0x631c37ce72a97393 := by decide
example : xxh64 0 [97, 115, 100, 102] = 0x415872f599cea71e := by decide
example : xxh64 0 (text s63) = 0x02a2e85470d6fd96 := by decide
example : xxh64 123 [] = 0xe0db84de91f3e198 := by decide
example : xxh64 0xffffffffffffffff [97, 115, 100, 102] = 0x9a2fd8473be539b6 := by decide
example : xxh64 54321 (text s63) = 0x1736d186daf5d1cd := by decide

end XXH64

namespace xxhash

open Go2Lean.Binary (leValue beValue)

/-! ## The functions with no loop -/

theorem le_eq (l : List UInt8) : leValue l = XXH64.le l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [XXH64.le, ← ih]
    simp only [leValue, List.reverse_cons]
    simp [beValue]
    omega

theorem slice_list (a : Slice UInt8) (lo hi : Int64) :
    ⦃ 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size ⦄ a.slice lo hi
    ⦃ fun r => r.data.toList = (a.data.toList.drop lo.toInt.toNat).take (hi.toInt.toNat - lo.toInt.toNat) ⦄ := by
  vcgen [Slice.slice]
  · simp [List.extract_eq_take_drop]
  · contradiction

theorem slice3_list (a : Slice UInt8) (lo hi max : Int64) :
    ⦃ 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ max.toInt ∧ max.toInt ≤ a.size ⦄ a.slice3 lo hi max
    ⦃ fun r => r.data.toList = (a.data.toList.drop lo.toInt.toNat).take (hi.toInt.toNat - lo.toInt.toNat) ⦄ := by
  vcgen [Slice.slice3, slice_list] <;> simp_all <;> omega

theorem u64_lane (b : Slice UInt8) :
    ⦃ 8 ≤ b.data.toList.length ⦄ u64 b ⦃ fun r => r = XXH64.lane64 b.data.toList ⦄ := by
  vcgen [u64]
  · simpa using ‹8 ≤ _›
  · rename_i h
    rw [XXH64.lane64, ← le_eq]
    apply UInt64.toNat_inj.mp
    rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    · rfl
    · have := UInt64.toNat_lt ‹UInt64›
      rw [h] at this; exact this

theorem conv32 (r : UInt32) : (conv r : UInt64).toNat = r.toNat := by
  have := UInt32.toNat_lt r
  show (UInt64.ofInt (r.toNat : Int)).toNat = r.toNat
  have e : ((r.toNat : Int) % 2 ^ 64).toNat = r.toNat := by omega
  rw [UInt64.ofInt, e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem conv8 (r : UInt8) : (conv r : UInt64) = UInt64.ofNat r.toNat := by
  have := UInt8.toNat_lt r
  have e : ((r.toNat : Int) % 2 ^ 64).toNat = r.toNat := by omega
  show UInt64.ofInt (r.toNat : Int) = _
  rw [UInt64.ofInt, e]

theorem conv_len (b : Slice UInt8) : (conv b.len : UInt64) = UInt64.ofNat b.data.toList.length := by
  have := b.size_lt
  show UInt64.ofInt b.len.toInt = _
  rw [Slice.toInt_len, UInt64.ofInt]
  apply UInt64.toNat_inj.mp
  simp [Slice.size]
  omega

theorem u32_lane (b : Slice UInt8) :
    ⦃ 4 ≤ b.data.toList.length ⦄ u32 b ⦃ fun r => (conv r : UInt64) = XXH64.lane32 b.data.toList ⦄ := by
  vcgen [u32]
  · simpa using ‹4 ≤ _›
  · rename_i r h
    rw [XXH64.lane32, ← le_eq]
    have hv : r.toNat = leValue (b.data.toList.take 4) := h
    rw [← hv]
    apply UInt64.toNat_inj.mp
    have := UInt32.toNat_lt r
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact conv32 r

theorem rol1_eq (x : UInt64) : rol1 x = pure (XXH64.rotl x 1) := rfl
theorem rol7_eq (x : UInt64) : rol7 x = pure (XXH64.rotl x 7) := rfl
theorem rol11_eq (x : UInt64) : rol11 x = pure (XXH64.rotl x 11) := rfl
theorem rol12_eq (x : UInt64) : rol12 x = pure (XXH64.rotl x 12) := rfl
theorem rol18_eq (x : UInt64) : rol18 x = pure (XXH64.rotl x 18) := rfl
theorem rol23_eq (x : UInt64) : rol23 x = pure (XXH64.rotl x 23) := rfl
theorem rol27_eq (x : UInt64) : rol27 x = pure (XXH64.rotl x 27) := rfl
theorem rol31_eq (x : UInt64) : rol31 x = pure (XXH64.rotl x 31) := rfl

theorem round_eq (a l : UInt64) : round a l = pure (XXH64.round a l) := by
  simp only [round, rol31_eq, pure_bind]; rfl

theorem mergeRound_eq (a v : UInt64) : mergeRound a v = pure (XXH64.mergeAccumulator a v) := by
  simp only [mergeRound, round_eq, pure_bind]; rfl

/-! ## One step of each loop of the specification -/

theorem lane64_take (l : List UInt8) : XXH64.lane64 (l.take 8) = XXH64.lane64 l := by
  simp [XXH64.lane64, List.take_take]

theorem lane32_take (l : List UInt8) : XXH64.lane32 (l.take 4) = XXH64.lane32 l := by
  simp [XXH64.lane32, List.take_take]

theorem take_rest (l : List UInt8) (k : Nat) : (l.drop k).take (l.length - k) = l.drop k := by
  rw [List.take_of_length_le]; simp

/-- The rest of the hash, from the accumulators `a` and the input `l` that is
left. `n` is the length of the whole input. -/
def rest (n : UInt64) (a : XXH64.Accs) (l : List UInt8) : UInt64 :=
  let (a, l) := XXH64.stripes (l.length / 32) a l
  XXH64.finish (XXH64.converge a + n) l

theorem rest_step {n : UInt64} {a : XXH64.Accs} {l : List UInt8} (h : 32 ≤ l.length) :
    rest n a l = rest n (XXH64.stripe a l) (l.drop 32) := by
  have : l.length / 32 = (l.drop 32).length / 32 + 1 := by simp only [List.length_drop]; omega
  rw [rest, this]; rfl

theorem rest_short {n : UInt64} {a : XXH64.Accs} {l : List UInt8} (h : ¬ 32 ≤ l.length) :
    rest n a l = XXH64.finish (XXH64.converge a + n) l := by
  have : l.length / 32 = 0 := by omega
  rw [rest, this]; rfl

theorem finish_step {h : UInt64} {l : List UInt8} (hl : 8 ≤ l.length) :
    XXH64.finish h l = XXH64.finish
      (XXH64.rotl (h ^^^ XXH64.round 0 (XXH64.lane64 l)) 27 * XXH64.prime1 + XXH64.prime4) (l.drop 8) := by
  have : l.length / 8 = (l.drop 8).length / 8 + 1 := by simp only [List.length_drop]; omega
  rw [XXH64.finish, this]; rfl

theorem finish_short {h : UInt64} {l : List UInt8} (hl : ¬ 8 ≤ l.length) :
    XXH64.finish h l =
      XXH64.avalanche (XXH64.bytes (XXH64.lane4 h l).1 (XXH64.lane4 h l).2) := by
  have : l.length / 8 = 0 := by omega
  rw [XXH64.finish, this]; rfl

theorem bytes_step {h : UInt64} {l : List UInt8} (hl : 0 < l.length) :
    XXH64.bytes h l = XXH64.bytes
      (XXH64.rotl (h ^^^ (UInt64.ofNat l[0].toNat * XXH64.prime5)) 11 * XXH64.prime1) (l.drop 1) := by
  cases l with
  | nil => simp at hl
  | cons b l => rfl

theorem xxh64_long {l : List UInt8} (h : 32 ≤ l.length) :
    XXH64.xxh64 0 l = rest (UInt64.ofNat l.length) (XXH64.init 0) l := by
  rw [XXH64.xxh64, ite_eq_left h]; rfl

theorem xxh64_short {l : List UInt8} (h : ¬ 32 ≤ l.length) :
    XXH64.xxh64 0 l = XXH64.finish (XXH64.prime5 + UInt64.ofNat l.length) l := by
  rw [XXH64.xxh64, ite_eq_right h]
  simp

theorem size_list (s : Slice UInt8) : (s.data.size : Int) = (s.data.toList.length : Int) := by simp

theorem ge32 (s : Slice UInt8) : 32 ≤ s.len ↔ 32 ≤ s.data.toList.length := by
  rw [Int64.le_iff_toInt_le, Slice.toInt_len, Slice.size, size_list]
  show (32 : Int) ≤ _ ↔ _; omega

theorem ge8 (s : Slice UInt8) : 8 ≤ s.len ↔ 8 ≤ s.data.toList.length := by
  rw [Int64.le_iff_toInt_le, Slice.toInt_len, Slice.size, size_list]
  show (8 : Int) ≤ _ ↔ _; omega

theorem ge4 (s : Slice UInt8) : 4 ≤ s.len ↔ 4 ≤ s.data.toList.length := by
  rw [Int64.le_iff_toInt_le, Slice.toInt_len, Slice.size, size_list]
  show (4 : Int) ≤ _ ↔ _; omega

theorem gt0 (s : Slice UInt8) : 0 < s.len ↔ 0 < s.data.toList.length := by
  rw [Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size, size_list]
  show (0 : Int) < _ ↔ _; omega

theorem i0 : Int64.toInt 0 = 0 := rfl
theorem i1 : Int64.toInt 1 = 1 := rfl
theorem i4 : Int64.toInt 4 = 4 := rfl
theorem i8 : Int64.toInt 8 = 8 := rfl
theorem i16 : Int64.toInt 16 = 16 := rfl
theorem i24 : Int64.toInt 24 = 24 := rfl
theorem i32 : Int64.toInt 32 = 32 := rfl
theorem n0 : Int.toNat 0 = 0 := rfl
theorem n1 : Int.toNat 1 = 1 := rfl
theorem n4 : Int.toNat 4 = 4 := rfl
theorem n8 : Int.toNat 8 = 8 := rfl
theorem n16 : Int.toNat 16 = 16 := rfl
theorem n24 : Int.toNat 24 = 24 := rfl
theorem n32 : Int.toNat 32 = 32 := rfl

/-! ## The loops: entry, one step, exit. `t` is the hash of the whole input. -/

section loops
variable {t n h v1 v2 v3 v4 k : UInt64} {m : Nat} {l p q p1 p2 p3 p4 : List UInt8}

theorem entry32 {l : List UInt8} (hl : 32 ≤ l.length) :
    rest (UInt64.ofNat l.length) ⟨primes.data[0]! + 14029467366897019727, 14029467366897019727, 0,
      -primes.data[0]!⟩ l = XXH64.xxh64 0 l := by
  have h1 : primes.data[0]! + 14029467366897019727 = 0 + XXH64.prime1 + XXH64.prime2 := by decide
  have h2 : (14029467366897019727 : UInt64) = 0 + XXH64.prime2 := by decide
  have h4 : -primes.data[0]! = 0 - XXH64.prime1 := by decide
  rw [xxh64_long hl, XXH64.init, ← h1, ← h2, ← h4]; rfl

theorem entry8 {l : List UInt8} (hl : ¬ 32 ≤ l.length) :
    XXH64.finish (2870177450012600261 + UInt64.ofNat l.length) l = XXH64.xxh64 0 l := by
  rw [xxh64_short hl]; rfl

theorem exit32 (i : rest n ⟨v1, v2, v3, v4⟩ l = t ∧ ¬ 32 ≤ l.length) :
    XXH64.finish (XXH64.mergeAccumulator (XXH64.mergeAccumulator (XXH64.mergeAccumulator
      (XXH64.mergeAccumulator (XXH64.rotl v1 1 + XXH64.rotl v2 7 + XXH64.rotl v3 12 + XXH64.rotl v4 18) v1)
      v2) v3) v4 + n) l = t := by
  rw [← i.1, rest_short i.2]; rfl

theorem step32 (i : l.length = m ∧ rest n ⟨v1, v2, v3, v4⟩ l = t ∧ (false = true → ¬ 32 ≤ l.length))
    (hl : 32 ≤ l.length) (h1 : p1 = l.take 8) (h2 : p2 = (l.drop 8).take 8)
    (h3 : p3 = (l.drop 16).take 8) (h4 : p4 = (l.drop 24).take 8) (hq : q = l.drop 32) :
    rest n ⟨XXH64.round v1 (XXH64.lane64 p1), XXH64.round v2 (XXH64.lane64 p2),
      XXH64.round v3 (XXH64.lane64 p3), XXH64.round v4 (XXH64.lane64 p4)⟩ q = t := by
  subst h1 h2 h3 h4 hq
  rw [← i.2.1, rest_step hl]
  simp only [lane64_take]; rfl

theorem step8 (i : l.length = m ∧ XXH64.finish h l = t ∧ (false = true → ¬ 8 ≤ l.length))
    (hl : 8 ≤ l.length) (hp : p = l.take 8) (hq : q = l.drop 8) :
    XXH64.finish (XXH64.rotl (h ^^^ XXH64.round 0 (XXH64.lane64 p)) 27 * 11400714785074694791 +
      9650029242287828579) q = t := by
  subst hp hq
  rw [← i.2.1, finish_step hl, lane64_take]; rfl

theorem exit8_lane4 (i : XXH64.finish h l = t ∧ ¬ 8 ≤ l.length) (hl : 4 ≤ l.length)
    (hk : k = XXH64.lane32 p) (hp : p = l.take 4) (hq : q = l.drop 4) :
    XXH64.avalanche (XXH64.bytes (XXH64.rotl (h ^^^ k * 11400714785074694791) 23 *
      14029467366897019727 + 1609587929392839161) q) = t := by
  subst hp hq
  rw [← i.1, finish_short i.2, XXH64.lane4, ite_eq_left hl, hk, lane32_take]; rfl

theorem exit8 (i : XXH64.finish h l = t ∧ ¬ 8 ≤ l.length) (hl : ¬ 4 ≤ l.length) :
    XXH64.avalanche (XXH64.bytes h l) = t := by
  rw [← i.1, finish_short i.2, XXH64.lane4, ite_eq_right hl]

theorem step1 {s : Slice UInt8}
    (i : s.data.toList.length = m ∧ XXH64.avalanche (XXH64.bytes h s.data.toList) = t ∧
      (false = true → ¬ 0 < s.data.toList.length))
    (hl : 0 < s.data.toList.length) (hq : q = s.data.toList.drop 1) :
    XXH64.avalanche (XXH64.bytes (XXH64.rotl (h ^^^ conv s.data[0]! * 2870177450012600261) 11 *
      11400714785074694791) q) = t := by
  subst hq
  have : s.data[0]! = s.data.toList[0] := by
    rw [getElem!_pos s.data 0 (by simpa using hl)]; simp
  rw [← i.2.1, bytes_step hl, conv8, this]; rfl

theorem exit1 (i : XXH64.avalanche (XXH64.bytes h l) = t ∧ ¬ 0 < l.length) :
    ((h ^^^ h >>> 33) * (14029467366897019727 : UInt64) ^^^ ((h ^^^ h >>> 33) * (14029467366897019727 : UInt64)) >>> 29) *
        (1609587929392839161 : UInt64) ^^^
      (((h ^^^ h >>> 33) * (14029467366897019727 : UInt64) ^^^ ((h ^^^ h >>> 33) * (14029467366897019727 : UInt64)) >>> 29) *
          (1609587929392839161 : UInt64)) >>> 32 = t := by
  have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [← i.1, this]; rfl

theorem decreases {j : Nat} {P : Prop} (i : l.length = m ∧ P) (hl : 0 < l.length) (hj : 0 < j)
    (hq : q = l.drop j) : q.length < m := by
  rw [hq, List.length_drop, ← i.1]; omega

theorem stop {P Q : Prop} (i : l.length = m ∧ P ∧ Q) : P := i.2.1

theorem lane_len {j w : Nat} (hq : p = (l.drop j).take w) (hl : j + w ≤ l.length) : w ≤ p.length := by
  rw [hq, List.length_take, List.length_drop]; omega

theorem lane_len0 {w : Nat} (hq : p = l.take w) (hl : w ≤ l.length) : w ≤ p.length := by
  rw [hq, List.length_take]; omega

end loops

theorem inv_swap {β : Type} (l : Lean.Loop) (init : β) (f : Unit → β → GoM (ForInStep β))
    (I J : Bool → β → Prop) (m : β → Nat) :
    Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk I) m =
      Gadget.forInLoopWithInvariantAndVariant l init f (WhileInvariant.mk J) m := rfl

/-! ## The headline theorem -/

attribute [local irreducible] XXH64.xxh64 XXH64.finish XXH64.avalanche XXH64.bytes XXH64.round
  XXH64.rotl XXH64.lane64 XXH64.lane32 rest

theorem Sum64_eq_xxh64 (b : Slice UInt8) :
    ⦃ True ⦄ Sum64 b ⦃ fun r => r = XXH64.xxh64 0 b.data.toList ⦄ := by
  unfold Sum64
  simp only [
    inv_swap (β := Slice UInt8 × UInt64 × UInt64 × UInt64 × UInt64) _ _ _ _ (fun done s =>
      rest (UInt64.ofNat b.data.toList.length) ⟨s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2⟩ s.1.data.toList =
        XXH64.xxh64 0 b.data.toList ∧ (done = true → ¬ 32 ≤ s.1.data.toList.length)),
    inv_swap (β := Slice UInt8 × UInt64) _ _ _
      (fun e x => match x with | (b_1, h) => have done := e; done = true → ¬ b_1.len ≥ 8)
      (fun done s => XXH64.finish s.2 s.1.data.toList = XXH64.xxh64 0 b.data.toList ∧
        (done = true → ¬ 8 ≤ s.1.data.toList.length)),
    inv_swap (β := Slice UInt8 × UInt64) _ _ _
      (fun e x => match x with | (b_1, h) => have done := e; done = true → ¬ b_1.len > 0)
      (fun done s => XXH64.avalanche (XXH64.bytes s.2 s.1.data.toList) = XXH64.xxh64 0 b.data.toList ∧
        (done = true → ¬ 0 < s.1.data.toList.length)),
    round_eq, mergeRound_eq, rol1_eq, rol7_eq, rol11_eq, rol12_eq, rol18_eq, rol23_eq, rol27_eq, pure_bind]
  vcgen [slice_list, slice3_list, u64_lane, u32_lane]
  all_goals simp only [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Lean.Order.meet_prop_eq_and, Assertion.NondetFun.evalsTo_pure,
    Lean.Order.CompleteLattice.ofProp_prop_eq, ge32, ge8, ge4, gt0,
    Slice.toInt_len, Slice.size, Go2Lean.natCast_eq_cast, Int.toNat_natCast, ← Array.length_toList,
    i0, i1, i4, i8, i16, i24, i32, n0, n1, n4, n8, n16, n24, n32, Nat.sub_zero, List.drop_zero,
    Nat.reduceSub, take_rest, forall_const, conv_len] at *
  all_goals try subst_vars
  all_goals first
    | omega
    | exact (by decide : (0 : Int) < (primes.data.toList.length : Int))
    | exact lane_len0 ‹_› (by omega)
    | exact lane_len (j := 8) ‹_› (by omega)
    | exact lane_len (j := 16) ‹_› (by omega)
    | exact lane_len (j := 24) ‹_› (by omega)
    | with_reducible exact entry32 ‹_›
    | with_reducible exact entry8 ‹_›
    | with_reducible exact exit32 ‹_›
    | with_reducible exact exit8_lane4 ‹_› ‹_› ‹_› ‹_› ‹_›
    | with_reducible exact exit8 ‹_› ‹_›
    | with_reducible exact exit1 ‹_›
    | with_reducible exact step1 ‹_› ‹_› ‹_›
    | with_reducible exact step8 ‹_› ‹_› ‹_› ‹_›
    | with_reducible exact step32 ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    | exact stop ‹_›
    | exact decreases (j := 1) ‹_› (by omega) (by decide) ‹_›
    | exact decreases (j := 8) ‹_› (by omega) (by decide) ‹_›
    | exact decreases (j := 32) ‹_› (by omega) (by decide) ‹_›

/-! ## The contracts of the other functions -/

theorem Digest.ResetWithSeed.correct : Digest.ResetWithSeed.spec := by
  intro d seed
  go_verify [Digest.ResetWithSeed]
go_spec Digest.ResetWithSeed.correct

theorem NewWithSeed.correct : NewWithSeed.spec := by
  intro seed
  go_verify [NewWithSeed]
go_spec NewWithSeed.correct

theorem New.correct : New.spec := by
  go_verify [New]
go_spec New.correct

theorem Digest.Reset.correct : Digest.Reset.spec := by
  intro d
  go_verify [Digest.Reset]
go_spec Digest.Reset.correct

theorem Digest.Size.correct : Digest.Size.spec := by
  intro d
  go_verify [Digest.Size]
go_spec Digest.Size.correct

theorem Digest.BlockSize.correct : Digest.BlockSize.spec := by
  intro d
  go_verify [Digest.BlockSize]
go_spec Digest.BlockSize.correct

theorem rol31.correct : rol31.spec := by
  intro x
  go_verify [rol31]
go_spec rol31.correct

theorem round.correct : round.spec := by
  intro acc input
  go_verify [round]
go_spec round.correct

theorem u64.correct : u64.spec := by
  intro b
  go_verify [u64]
go_spec u64.correct

theorem rol1.correct : rol1.spec := by
  intro x
  go_verify [rol1]
go_spec rol1.correct

theorem rol7.correct : rol7.spec := by
  intro x
  go_verify [rol7]
go_spec rol7.correct

theorem rol12.correct : rol12.spec := by
  intro x
  go_verify [rol12]
go_spec rol12.correct

theorem rol18.correct : rol18.spec := by
  intro x
  go_verify [rol18]
go_spec rol18.correct

theorem mergeRound.correct : mergeRound.spec := by
  intro acc val
  go_verify [mergeRound]
go_spec mergeRound.correct

theorem rol27.correct : rol27.spec := by
  intro x
  go_verify [rol27]
go_spec rol27.correct

theorem u32.correct : u32.spec := by
  intro b
  go_verify [u32]
go_spec u32.correct

theorem rol23.correct : rol23.spec := by
  intro x
  go_verify [rol23]
go_spec rol23.correct

theorem rol11.correct : rol11.spec := by
  intro x
  go_verify [rol11]
go_spec rol11.correct

theorem appendUint64.correct : appendUint64.spec := by
  intro b x
  go_verify [appendUint64]
go_spec appendUint64.correct

theorem consumeUint64.correct : consumeUint64.spec := by
  intro b
  go_verify [consumeUint64]
go_spec consumeUint64.correct

/-- The same as an equation: `Sum64` returns, with no panic, and the result is
the hash. -/
theorem Sum64_returns (b : Slice UInt8) : Sum64 b = pure (XXH64.xxh64 0 b.data.toList) := by
  obtain ⟨r, h, e⟩ := GoM.ok_of_triple (Sum64_eq_xxh64 b) trivial
  rw [h, e]; rfl

theorem Sum64.correct : Sum64.spec := by
  intro b
  exact Std.triple_of fun _ => ⟨_, Sum64_returns b, trivial⟩
go_spec Sum64.correct

end xxhash
