/-
Proofs of the contracts of package ulid, and the headline theorems of the
corpus entry (corpus/oklog-ulid/README.md): `UnmarshalText_returns` and
`UnmarshalText_String`, at the end of the file.

`decode` and `encode` are what `parse` and `MarshalTextTo` compute, with no
panic and no early return. The proof has three parts: the two functions are
equal to these, `decode` undoes `encode` byte by byte, and the contracts.
-/
import ulid_gen

open Go2Lean Std.WP

namespace ulid

def D (x : UInt8) : UInt8 := dec.data[x.toNat]!
theorem dec_get (x : UInt8) : dec.get (conv x) = pure (D x) := by
  have h : (conv x : Int64).toInt = (x.toNat : Int) := by go_norm
  have := x.toNat_lt
  simp only [Slice.get, h]
  rw [ite_eq_left ⟨by omega, by simp only [dec.size_eq]; omega⟩]
  rfl
abbrev encList : List UInt8 := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 78, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90]
def E (x : UInt8) : UInt8 := encList[x.toNat]!
theorem enc_get (x : UInt8) (h : x < 32) (p) : (GoString.ofList encList p).get (conv x) = pure (E x) := by
  have h1 : (conv x : Int64).toInt = (x.toNat : Int) := by go_norm
  have h2 : x.toNat < 32 := h
  simp only [GoString.get, h1]
  rw [ite_eq_left ⟨by omega, by show (x.toNat:Int) < ((32:Nat):Int); omega⟩]
  rw [Int.toNat_natCast]; simp only [E, ← List.getElem!_toArray]; rfl
set_option maxRecDepth 100000 in
theorem DE : ∀ x : Fin 32, D (E (UInt8.ofNat x.val)) = UInt8.ofNat x.val := by decide
theorem vget {v : Slice UInt8} {n : Nat} (hv : v.data.size = n) (i : Int64) (h : 0 ≤ i.toInt ∧ i.toInt < n) :
    v.get i = pure (v.data[i.toInt.toNat]!) := by
  subst hv; simp only [Slice.get]; rw [ite_eq_left h]
theorem vset {v : Slice UInt8} {n : Nat} (hv : v.data.size = n) (i : Int64) (x : UInt8) (h : 0 ≤ i.toInt ∧ i.toInt < n) :
    v.set i x = pure ⟨v.data.setIfInBounds i.toInt.toNat x, by simp [v.size_lt]⟩ := by
  subst hv; simp only [Slice.set]; rw [ite_eq_left h]

theorem vget_bind {β : Type} {v : Slice UInt8} {n : Nat} (hv : v.data.size = n) (i : Int64) (k : UInt8 → GoM β)
    (h : 0 ≤ i.toInt ∧ i.toInt < n) : (v.get i >>= k) = k (v.data[i.toInt.toNat]!) := by
  rw [vget hv i h, pure_bind]
theorem dec_bind {β : Type} (x : UInt8) (k : UInt8 → GoM β) : (dec.get (conv x) >>= k) = k (D x) := by
  rw [dec_get, pure_bind]
/-- `a` with the byte `x` at `i`. -/
def put (a : Slice UInt8) (i : Nat) (x : UInt8) : Slice UInt8 := ⟨a.data.setIfInBounds i x, by simp [a.size_lt]⟩
theorem put_size (a : Slice UInt8) (i : Nat) (x : UInt8) : (put a i x).data.size = a.data.size := by simp [put]
theorem put_get (a : Slice UInt8) (i j : Nat) (x : UInt8) (h : i < a.data.size) :
    (put a i x).data[j]! = if j = i then x else a.data[j]! := by
  simp only [put, getElem!_def, Array.getElem?_setIfInBounds, h]
  by_cases hj : i = j
  · subst hj; simp
  · simp [hj, Ne.symm hj]
theorem modify_bind {β : Type} {a : Slice UInt8} {n : Nat} (i : Int64) (x : UInt8) (k : Option ULID → GoM β)
    (ha : a.data.size = n) (h : 0 ≤ i.toInt ∧ i.toInt < n) :
    (Ptr.modify (some a) (fun s => s.set i x) >>= k) = k (some (put a i.toInt.toNat x)) := by
  simp only [Ptr.modify, Ptr.get, pure_bind, vset ha i x h]; rfl
theorem u8 {p : UInt8 → Prop} (h : ∀ n : Fin 256, p (UInt8.ofNat n.val)) (w : UInt8) : p w := by
  have := h ⟨w.toNat, w.toNat_lt⟩
  simpa using this
attribute [local irreducible] dec Slice.get Slice.set Ptr.modify GoString.get D E put
theorem sz_put {a : Slice UInt8} {n : Nat} (h : a.data.size = n) (i : Nat) (x : UInt8) : (put a i x).data.size = n := by
  rw [put_size, h]
theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b r : α} (h : c) (hr : a = r) : ite c a b = r := by rw [ite_eq_left h, hr]
theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b r : α} (h : ¬c) (hr : b = r) : ite c a b = r := by rw [ite_eq_right h, hr]
theorem p_bind {α β : Type} (x : α) (k : α → GoM β) : (pure x >>= k) = k x := pure_bind x k

/-- What `parse` writes to `a` for the text `v`. -/
def decode (v a : Slice UInt8) : Slice UInt8 :=
  put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put a 0 (D v.data[0]! <<< 5 ||| D v.data[1]!)
   ) 1 (D v.data[2]! <<< 3 ||| D v.data[3]! >>> 2)
   ) 2 ((D v.data[3]! <<< 6 ||| D v.data[4]! <<< 1) ||| D v.data[5]! >>> 4)
   ) 3 (D v.data[5]! <<< 4 ||| D v.data[6]! >>> 1)
   ) 4 ((D v.data[6]! <<< 7 ||| D v.data[7]! <<< 2) ||| D v.data[8]! >>> 3)
   ) 5 (D v.data[8]! <<< 5 ||| D v.data[9]!)
   ) 6 (D v.data[10]! <<< 3 ||| D v.data[11]! >>> 2)
   ) 7 ((D v.data[11]! <<< 6 ||| D v.data[12]! <<< 1) ||| D v.data[13]! >>> 4)
   ) 8 (D v.data[13]! <<< 4 ||| D v.data[14]! >>> 1)
   ) 9 ((D v.data[14]! <<< 7 ||| D v.data[15]! <<< 2) ||| D v.data[16]! >>> 3)
   ) 10 (D v.data[16]! <<< 5 ||| D v.data[17]!)
   ) 11 (D v.data[18]! <<< 3 ||| D v.data[19]! >>> 2)
   ) 12 ((D v.data[19]! <<< 6 ||| D v.data[20]! <<< 1) ||| D v.data[21]! >>> 4)
   ) 13 (D v.data[21]! <<< 4 ||| D v.data[22]! >>> 1)
   ) 14 ((D v.data[22]! <<< 7 ||| D v.data[23]! <<< 2) ||| D v.data[24]! >>> 3)
   ) 15 (D v.data[24]! <<< 5 ||| D v.data[25]!)

/-- What `MarshalTextTo` writes to `d` for the ULID `a`. -/
def encode (a d : Slice UInt8) : Slice UInt8 :=
  put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put d 0 (E ((a.data[0]! &&& 224) >>> 5))
   ) 1 (E (a.data[0]! &&& 31))
   ) 2 (E ((a.data[1]! &&& 248) >>> 3))
   ) 3 (E (((a.data[1]! &&& 7) <<< 2) ||| ((a.data[2]! &&& 192) >>> 6)))
   ) 4 (E ((a.data[2]! &&& 62) >>> 1))
   ) 5 (E (((a.data[2]! &&& 1) <<< 4) ||| ((a.data[3]! &&& 240) >>> 4)))
   ) 6 (E (((a.data[3]! &&& 15) <<< 1) ||| ((a.data[4]! &&& 128) >>> 7)))
   ) 7 (E ((a.data[4]! &&& 124) >>> 2))
   ) 8 (E (((a.data[4]! &&& 3) <<< 3) ||| ((a.data[5]! &&& 224) >>> 5)))
   ) 9 (E (a.data[5]! &&& 31))
   ) 10 (E ((a.data[6]! &&& 248) >>> 3))
   ) 11 (E (((a.data[6]! &&& 7) <<< 2) ||| ((a.data[7]! &&& 192) >>> 6)))
   ) 12 (E ((a.data[7]! &&& 62) >>> 1))
   ) 13 (E (((a.data[7]! &&& 1) <<< 4) ||| ((a.data[8]! &&& 240) >>> 4)))
   ) 14 (E (((a.data[8]! &&& 15) <<< 1) ||| ((a.data[9]! &&& 128) >>> 7)))
   ) 15 (E ((a.data[9]! &&& 124) >>> 2))
   ) 16 (E (((a.data[9]! &&& 3) <<< 3) ||| ((a.data[10]! &&& 224) >>> 5)))
   ) 17 (E (a.data[10]! &&& 31))
   ) 18 (E ((a.data[11]! &&& 248) >>> 3))
   ) 19 (E (((a.data[11]! &&& 7) <<< 2) ||| ((a.data[12]! &&& 192) >>> 6)))
   ) 20 (E ((a.data[12]! &&& 62) >>> 1))
   ) 21 (E (((a.data[12]! &&& 1) <<< 4) ||| ((a.data[13]! &&& 240) >>> 4)))
   ) 22 (E (((a.data[13]! &&& 15) <<< 1) ||| ((a.data[14]! &&& 128) >>> 7)))
   ) 23 (E ((a.data[14]! &&& 124) >>> 2))
   ) 24 (E (((a.data[14]! &&& 3) <<< 3) ||| ((a.data[15]! &&& 224) >>> 5)))
   ) 25 (E (a.data[15]! &&& 31))

macro "size_ok" : tactic => `(tactic| (repeat (first | assumption | apply sz_put)))
theorem decode_size {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data.size = 16 := by
  unfold decode; size_ok
theorem encode_size {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data.size = 26 := by
  unfold encode; size_ok

macro "steps" h:ident : tactic => `(tactic| repeat (first
  | refine (vget_bind $h _ _ (by decide)).trans ?_
  | refine (dec_bind _ _).trans ?_
  | refine (modify_bind (n := 16) _ _ _ (by size_ok) (by decide)).trans ?_))

theorem len_n {v : Slice UInt8} {n : Nat} (hv : v.data.size = n) (m : Int64) (hm : m.toInt = n) : v.len = m := by
  apply Int64.toInt_inj.mp; rw [Slice.toInt_len, Slice.size, hv, hm]

/-- `parse` on a text of 26 bytes that does not overflow, with no strict check. -/
theorem parse_ok (v a : Slice UInt8) (hv : v.data.size = 26) (ha : a.data.size = 16) (h7 : ¬ v.data[0]! > 55) :
    parse v false (some a) = pure (none, some (decode v a)) := by
  unfold parse
  refine ite_f (by simp [len_n hv 26 rfl]) ?_
  refine (p_bind _ _).trans ?_
  refine ite_f (by simp) ?_
  refine (vget_bind hv _ _ (by decide)).trans ?_
  refine ite_f h7 ?_
  steps hv
  rfl

theorem or_lt (a b : UInt8) (ha : a < 32) (hb : b < 32) : a ||| b < 32 := by
  show (a ||| b).toNat < 32
  rw [UInt8.toNat_or]
  exact Nat.or_lt_two_pow (n := 5) ha hb
set_option maxRecDepth 100000 in
theorem b224 : ∀ w : UInt8, (w &&& 224) >>> 5 < 32 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem b31 : ∀ w : UInt8, (w &&& 31) < 32 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem b248 : ∀ w : UInt8, (w &&& 248) >>> 3 < 32 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem b62 : ∀ w : UInt8, (w &&& 62) >>> 1 < 32 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem b124 : ∀ w : UInt8, (w &&& 124) >>> 2 < 32 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem b192 : ∀ w : UInt8, (w &&& 192) >>> 6 < 32 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem b240 : ∀ w : UInt8, (w &&& 240) >>> 4 < 32 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem b128 : ∀ w : UInt8, (w &&& 128) >>> 7 < 32 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem c7 : ∀ w : UInt8, (w &&& 7) <<< 2 < 32 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem c1 : ∀ w : UInt8, (w &&& 1) <<< 4 < 32 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem c15 : ∀ w : UInt8, (w &&& 15) <<< 1 < 32 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem c3 : ∀ w : UInt8, (w &&& 3) <<< 3 < 32 := u8 (by decide)
macro "small" : tactic => `(tactic| simp only [or_lt, b224, b31, b248, b62, b124, b192, b240, b128, c7, c1, c15, c3])
theorem enc_bind {β : Type} (x : UInt8) (p) (k : UInt8 → GoM β) (h : x < 32) :
    ((GoString.ofList encList p).get (conv x) >>= k) = k (E x) := by
  rw [enc_get x h p, pure_bind]
theorem set_bind {β : Type} {a : Slice UInt8} {n : Nat} (i : Int64) (x : UInt8) (k : Slice UInt8 → GoM β)
    (ha : a.data.size = n) (h : 0 ≤ i.toInt ∧ i.toInt < n) : (a.set i x >>= k) = k (put a i.toInt.toNat x) := by
  rw [vset ha i x h, pure_bind]; unfold put; rfl

set_option maxHeartbeats 2000000 in
/-- `MarshalTextTo` on a buffer of 26 bytes. -/
theorem marshal_ok (a d : Slice UInt8) (ha : a.data.size = 16) (hd : d.data.size = 26) :
    ULID.MarshalTextTo a d = pure (none, encode a d) := by
  unfold ULID.MarshalTextTo
  refine ite_f (by simp [len_n hd 26 rfl]) ?_
  repeat (first
    | refine (vget_bind ha _ _ (by decide)).trans ?_
    | refine (enc_bind _ _ _ (by small)).trans ?_
    | refine (set_bind (n := 26) _ _ _ (by size_ok) (by decide)).trans ?_)
  rfl

/-! ## The values -/

theorem dv0 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[0]! = D v.data[0]! <<< 5 ||| D v.data[1]! := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv1 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[1]! = D v.data[2]! <<< 3 ||| D v.data[3]! >>> 2 := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv2 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[2]! = (D v.data[3]! <<< 6 ||| D v.data[4]! <<< 1) ||| D v.data[5]! >>> 4 := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv3 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[3]! = D v.data[5]! <<< 4 ||| D v.data[6]! >>> 1 := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv4 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[4]! = (D v.data[6]! <<< 7 ||| D v.data[7]! <<< 2) ||| D v.data[8]! >>> 3 := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv5 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[5]! = D v.data[8]! <<< 5 ||| D v.data[9]! := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv6 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[6]! = D v.data[10]! <<< 3 ||| D v.data[11]! >>> 2 := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv7 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[7]! = (D v.data[11]! <<< 6 ||| D v.data[12]! <<< 1) ||| D v.data[13]! >>> 4 := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv8 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[8]! = D v.data[13]! <<< 4 ||| D v.data[14]! >>> 1 := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv9 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[9]! = (D v.data[14]! <<< 7 ||| D v.data[15]! <<< 2) ||| D v.data[16]! >>> 3 := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv10 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[10]! = D v.data[16]! <<< 5 ||| D v.data[17]! := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv11 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[11]! = D v.data[18]! <<< 3 ||| D v.data[19]! >>> 2 := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv12 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[12]! = (D v.data[19]! <<< 6 ||| D v.data[20]! <<< 1) ||| D v.data[21]! >>> 4 := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv13 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[13]! = D v.data[21]! <<< 4 ||| D v.data[22]! >>> 1 := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv14 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[14]! = (D v.data[22]! <<< 7 ||| D v.data[23]! <<< 2) ||| D v.data[24]! >>> 3 := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem dv15 {v a : Slice UInt8} (ha : a.data.size = 16) : (decode v a).data[15]! = D v.data[24]! <<< 5 ||| D v.data[25]! := by
  unfold decode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 16 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev0 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[0]! = E ((a.data[0]! &&& 224) >>> 5) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev1 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[1]! = E (a.data[0]! &&& 31) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev2 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[2]! = E ((a.data[1]! &&& 248) >>> 3) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev3 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[3]! = E (((a.data[1]! &&& 7) <<< 2) ||| ((a.data[2]! &&& 192) >>> 6)) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev4 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[4]! = E ((a.data[2]! &&& 62) >>> 1) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev5 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[5]! = E (((a.data[2]! &&& 1) <<< 4) ||| ((a.data[3]! &&& 240) >>> 4)) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev6 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[6]! = E (((a.data[3]! &&& 15) <<< 1) ||| ((a.data[4]! &&& 128) >>> 7)) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev7 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[7]! = E ((a.data[4]! &&& 124) >>> 2) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev8 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[8]! = E (((a.data[4]! &&& 3) <<< 3) ||| ((a.data[5]! &&& 224) >>> 5)) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev9 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[9]! = E (a.data[5]! &&& 31) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev10 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[10]! = E ((a.data[6]! &&& 248) >>> 3) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev11 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[11]! = E (((a.data[6]! &&& 7) <<< 2) ||| ((a.data[7]! &&& 192) >>> 6)) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev12 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[12]! = E ((a.data[7]! &&& 62) >>> 1) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev13 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[13]! = E (((a.data[7]! &&& 1) <<< 4) ||| ((a.data[8]! &&& 240) >>> 4)) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev14 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[14]! = E (((a.data[8]! &&& 15) <<< 1) ||| ((a.data[9]! &&& 128) >>> 7)) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev15 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[15]! = E ((a.data[9]! &&& 124) >>> 2) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev16 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[16]! = E (((a.data[9]! &&& 3) <<< 3) ||| ((a.data[10]! &&& 224) >>> 5)) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev17 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[17]! = E (a.data[10]! &&& 31) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev18 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[18]! = E ((a.data[11]! &&& 248) >>> 3) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev19 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[19]! = E (((a.data[11]! &&& 7) <<< 2) ||| ((a.data[12]! &&& 192) >>> 6)) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev20 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[20]! = E ((a.data[12]! &&& 62) >>> 1) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev21 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[21]! = E (((a.data[12]! &&& 1) <<< 4) ||| ((a.data[13]! &&& 240) >>> 4)) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev22 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[22]! = E (((a.data[13]! &&& 15) <<< 1) ||| ((a.data[14]! &&& 128) >>> 7)) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev23 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[23]! = E ((a.data[14]! &&& 124) >>> 2) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev24 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[24]! = E (((a.data[14]! &&& 3) <<< 3) ||| ((a.data[15]! &&& 224) >>> 5)) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
theorem ev25 {a d : Slice UInt8} (hd : d.data.size = 26) : (encode a d).data[25]! = E (a.data[15]! &&& 31) := by
  unfold encode
  repeat first
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_left (by decide)]
    | rw [put_get _ _ _ _ (by rw [show Array.size _ = 26 from by size_ok]; decide), ite_eq_right (by decide)]
set_option maxRecDepth 100000 in
theorem de : ∀ x : UInt8, x < 32 → D (E x) = x := u8 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem z0 : ∀ w : UInt8, ((w &&& 192) >>> 6) >>> 2 = 0 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem z1 : ∀ w : UInt8, ((w &&& 7) <<< 2) <<< 6 = 0 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem z2 : ∀ w : UInt8, ((w &&& 240) >>> 4) >>> 4 = 0 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem z3 : ∀ w : UInt8, ((w &&& 1) <<< 4) <<< 4 = 0 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem z4 : ∀ w : UInt8, ((w &&& 128) >>> 7) >>> 1 = 0 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem z5 : ∀ w : UInt8, ((w &&& 15) <<< 1) <<< 7 = 0 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem z6 : ∀ w : UInt8, ((w &&& 224) >>> 5) >>> 3 = 0 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem z7 : ∀ w : UInt8, ((w &&& 3) <<< 3) <<< 5 = 0 := u8 (by decide)
set_option maxRecDepth 100000 in
theorem o0 : ∀ w : UInt8, ((w &&& 224) >>> 5) <<< 5 ||| (w &&& 31) = w := u8 (by decide)
set_option maxRecDepth 100000 in
theorem o1 : ∀ w : UInt8, ((w &&& 248) >>> 3) <<< 3 ||| ((w &&& 7) <<< 2) >>> 2 = w := u8 (by decide)
set_option maxRecDepth 100000 in
theorem o2 : ∀ w : UInt8, ((w &&& 192) >>> 6) <<< 6 ||| ((w &&& 62) >>> 1) <<< 1 ||| ((w &&& 1) <<< 4) >>> 4 = w := u8 (by decide)
set_option maxRecDepth 100000 in
theorem o3 : ∀ w : UInt8, ((w &&& 240) >>> 4) <<< 4 ||| ((w &&& 15) <<< 1) >>> 1 = w := u8 (by decide)
set_option maxRecDepth 100000 in
theorem o4 : ∀ w : UInt8, ((w &&& 128) >>> 7) <<< 7 ||| ((w &&& 124) >>> 2) <<< 2 ||| ((w &&& 3) <<< 3) >>> 3 = w := u8 (by decide)
set_option maxRecDepth 100000 in
theorem first_ok : ∀ w : UInt8, ¬ E ((w &&& 224) >>> 5) > 55 := u8 (by decide +kernel)
theorem or_shl (a b c : UInt8) : (a ||| b) <<< c = a <<< c ||| b <<< c := by
  apply UInt8.toBitVec_inj.mp; simp [BitVec.shiftLeft_or_distrib]
theorem or_shr (a b c : UInt8) : (a ||| b) >>> c = a >>> c ||| b >>> c := by
  apply UInt8.toBitVec_inj.mp; simp [BitVec.ushiftRight_or_distrib]
theorem zor (a : UInt8) : 0 ||| a = a := UInt8.zero_or
theorem orz (a : UInt8) : a ||| 0 = a := UInt8.or_zero

set_option linter.unusedSimpArgs false in
/-- `decode` gives back what `encode` writes. -/
theorem decode_encode {a d b : Slice UInt8} (ha : a.data.size = 16) (hd : d.data.size = 26) (hb : b.data.size = 16) :
    decode (encode a d) b = a := by
  have h : ∀ k : Nat, k < 16 → (decode (encode a d) b).data[k]! = a.data[k]! := by
    intro k hk
    match k, hk with
    | 0, _ =>
      rw [dv0 hb, ev0 hd, ev1 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 1, _ =>
      rw [dv1 hb, ev2 hd, ev3 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 2, _ =>
      rw [dv2 hb, ev3 hd, ev4 hd, ev5 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 3, _ =>
      rw [dv3 hb, ev5 hd, ev6 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 4, _ =>
      rw [dv4 hb, ev6 hd, ev7 hd, ev8 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 5, _ =>
      rw [dv5 hb, ev8 hd, ev9 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 6, _ =>
      rw [dv6 hb, ev10 hd, ev11 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 7, _ =>
      rw [dv7 hb, ev11 hd, ev12 hd, ev13 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 8, _ =>
      rw [dv8 hb, ev13 hd, ev14 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 9, _ =>
      rw [dv9 hb, ev14 hd, ev15 hd, ev16 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 10, _ =>
      rw [dv10 hb, ev16 hd, ev17 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 11, _ =>
      rw [dv11 hb, ev18 hd, ev19 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 12, _ =>
      rw [dv12 hb, ev19 hd, ev20 hd, ev21 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 13, _ =>
      rw [dv13 hb, ev21 hd, ev22 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 14, _ =>
      rw [dv14 hb, ev22 hd, ev23 hd, ev24 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | 15, _ =>
      rw [dv15 hb, ev24 hd, ev25 hd]
      simp (discharger := small) only [de, or_shl, or_shr, zor, orz, z0, z1, z2, z3, z4, z5, z6, z7, o0, o1, o2, o3, o4]
    | n + 16, h => omega
  have hs := decode_size (v := encode a d) hb
  have : (decode (encode a d) b).data = a.data := by
    apply Array.ext (by rw [hs, ha])
    intro i h1 h2
    have := h i (by omega)
    simpa [getElem!_pos, h1, h2] using this
  cases a; cases hh : decode (encode _ d) b; simp_all

/-! ## `parse`, for each text -/

/-- The call returns, and its result has the property. -/
def Good {α : Type} (P : α → Prop) (m : GoM α) : Prop := ∃ r, m = pure r ∧ P r
theorem Good.ret {α : Type} {P : α → Prop} (r : α) (h : P r) : Good P (pure r) := ⟨r, rfl, h⟩
theorem Good.bnd {α β : Type} {P : β → Prop} {m : GoM α} {k : α → GoM β} (hm : Good (fun _ => True) m)
    (hk : ∀ a, Good P (k a)) : Good P (m >>= k) := by
  obtain ⟨a, rfl, _⟩ := hm; rw [pure_bind]; exact hk a
theorem Good.cond {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : GoM α} (ha : Good P a) (hb : Good P b) :
    Good P (ite c a b) := by split <;> assumption
theorem Good.step {α : Type} {P : α → Prop} {a b : GoM α} (h : a = b) (hb : Good P b) : Good P a := h ▸ hb
theorem Good.vget {v : Slice UInt8} {n : Nat} (hv : v.data.size = n) (i : Int64) (h : 0 ≤ i.toInt ∧ i.toInt < n) :
    Good (fun _ => True) (v.get i) := ⟨_, ulid.vget hv i h, trivial⟩
theorem Good.dget (x : UInt8) : Good (fun _ => True) (dec.get (conv x)) := ⟨_, dec_get x, trivial⟩

/-- An `id` that is not nil. -/
def IdOk (r : Option Go2Lean.Err × Option ULID) : Prop := ∃ b : ULID, r.2 = some b ∧ b.data.size = 16

theorem parse_good (v a : Slice UInt8) (strict : Bool) (ha : a.data.size = 16) : Good IdOk (parse v strict (some a)) := by
  by_cases hv : v.data.size = 26
  · unfold parse
    dsimp only
    repeat' first
      | exact Good.ret _ ⟨_, rfl, by size_ok⟩
      | exact Good.ret _ trivial
      | exact Good.vget hv _ (by decide)
      | exact Good.dget _
      | refine Good.cond ?_ ?_
      | refine Good.step (modify_bind (n := 16) _ _ _ (by size_ok) (by decide)) ?_
      | refine Good.bnd ?_ fun _ => ?_
  · have : v.len ≠ 26 := by
      intro h
      have := congrArg Int64.toInt h
      rw [Slice.toInt_len, Slice.size] at this
      exact hv (by have h2 : Int64.toInt 26 = 26 := rfl; omega)
    exact ⟨(ErrDataSize, some a), by unfold parse; exact ite_t this rfl, a, rfl, ha⟩

theorem zeros : (Slice.make 26 : GoM (Slice UInt8)) = pure (Slice.ofList (List.replicate 26 0)) := by rfl

/-- `String` writes `encode`. -/
theorem string_ok (a : ULID) (ha : a.data.size = 16) :
    ULID.String a = pure (GoString.ofSlice (encode a (Slice.ofList (List.replicate 26 0)))) := by
  unfold ULID.String
  dsimp only
  rw [zeros, pure_bind, marshal_ok a _ ha rfl, pure_bind]

/-! ## The contracts -/

theorem toN {n m : Nat} (h : Int.ofNat n = Int.ofNat m) : n = m := Int.ofNat.inj h
theorem ofN {n m : Nat} (h : n = m) : Int.ofNat n = Int.ofNat m := congrArg _ h

theorem Timestamp.correct : Timestamp.spec := by
  intro t
  go_verify [Timestamp]
go_spec Timestamp.correct

theorem Now.correct : Now.spec := by
  go_verify [Now]
go_spec Now.correct

theorem parse.correct : parse.spec := by
  intro v strict id
  refine Std.triple_of fun ⟨hn, ha⟩ => ?_
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨⟨e, _⟩, hr, b, rfl, hb⟩ := parse_good v a strict (toN (m := 16) ha)
  exact ⟨_, hr, by simp, ofN (m := 16) hb⟩
go_spec parse.correct

theorem ULID.Bytes.correct : ULID.Bytes.spec := by
  intro id
  go_verify [ULID.Bytes]
go_spec ULID.Bytes.correct

theorem ULID.MarshalTextTo.correct : ULID.MarshalTextTo.spec := by
  intro id dst
  refine Std.triple_of fun ha => ?_
  have ha' : id.data.size = 16 := toN (m := 16) ha
  by_cases hd : dst.data.size = 26
  · exact ⟨_, marshal_ok id dst ha' hd, ofN ((encode_size hd).trans hd.symm)⟩
  · have : dst.len ≠ 26 := fun h => hd (by
      have := congrArg Int64.toInt h
      rw [Slice.toInt_len, Slice.size] at this
      have h2 : Int64.toInt 26 = 26 := rfl; omega)
    exact ⟨(ErrBufferSize, dst), by unfold ULID.MarshalTextTo; exact ite_t this rfl, rfl⟩
go_spec ULID.MarshalTextTo.correct

theorem ULID.String.correct : ULID.String.spec := by
  intro id
  refine Std.triple_of fun ha => ?_
  exact ⟨_, string_ok id (toN (m := 16) ha), ofN (m := 26) (encode_size (d := Slice.ofList (List.replicate 26 0)) rfl)⟩
go_spec ULID.String.correct

theorem ULID.MarshalBinaryTo.correct : ULID.MarshalBinaryTo.spec := by
  intro id dst
  go_verify [ULID.MarshalBinaryTo]
go_spec ULID.MarshalBinaryTo.correct

theorem ULID.UnmarshalBinary.correct : ULID.UnmarshalBinary.spec := by
  intro id data
  go_verify [ULID.UnmarshalBinary]
go_spec ULID.UnmarshalBinary.correct

theorem ULID.UnmarshalText.correct : ULID.UnmarshalText.spec := by
  intro id v
  go_verify [ULID.UnmarshalText]
go_spec ULID.UnmarshalText.correct

theorem ULID.Time.correct : ULID.Time.spec := by
  intro id
  go_verify [ULID.Time]
go_spec ULID.Time.correct

theorem Time.correct : Time.spec := by
  intro ms
  go_verify [Time]
go_spec Time.correct

theorem ULID.Timestamp.correct : ULID.Timestamp.spec := by
  intro id
  go_verify [ULID.Timestamp]
go_spec ULID.Timestamp.correct

theorem ULID.Compare.correct : ULID.Compare.spec := by
  intro id other
  go_verify [ULID.Compare]
go_spec ULID.Compare.correct

theorem ULID.IsZero.correct : ULID.IsZero.spec := by
  intro id
  go_verify [ULID.IsZero]
go_spec ULID.IsZero.correct

theorem ULID.Entropy.correct : ULID.Entropy.spec := by
  intro id
  go_verify [ULID.Entropy]
go_spec ULID.Entropy.correct

theorem ULID.SetEntropy.correct : ULID.SetEntropy.spec := by
  intro id e
  go_verify [ULID.SetEntropy]
go_spec ULID.SetEntropy.correct

theorem uint80.IsZero.correct : uint80.IsZero.spec := by
  intro u
  go_verify [uint80.IsZero]
go_spec uint80.IsZero.correct

theorem uint80.Add.correct : uint80.Add.spec := by
  intro u n
  go_verify [uint80.Add]
go_spec uint80.Add.correct

theorem uint80.AppendTo.correct : uint80.AppendTo.spec := by
  intro u bs
  go_verify [uint80.AppendTo]
go_spec uint80.AppendTo.correct

theorem uint80.SetBytes.correct : uint80.SetBytes.spec := by
  intro u bs
  go_verify [uint80.SetBytes]
go_spec uint80.SetBytes.correct

/-! ## The headline theorems -/

/-- **Headline theorem 1.** `UnmarshalText` never panics and always ends: for each text `v`, and each `id`
that is not nil (a ULID is an array of 16 bytes). -/
theorem UnmarshalText_returns (id : ULID) (h : id.size = 16) (v : Slice UInt8) :
    ∃ r, ULID.UnmarshalText (some id) v = .ok r := by
  obtain ⟨r, hr, _⟩ := parse_good v id false h
  exact ⟨(r.1, r.2), by unfold ULID.UnmarshalText; dsimp only; rw [hr]; rfl⟩

/-- **Headline theorem 2.** `UnmarshalText` gives back each ULID that `String` writes: the call has a nil
error, and `id` is `u` after it. -/
theorem UnmarshalText_String (u id : ULID) (hu : u.size = 16) (h : id.size = 16) :
    ∃ s, ULID.String u = .ok s ∧ ULID.UnmarshalText (some id) (GoString.toSlice s) = .ok (none, some u) := by
  refine ⟨_, string_ok u hu, ?_⟩
  have hd : (Slice.ofList (List.replicate 26 (0 : UInt8))).data.size = 26 := rfl
  have hv : GoString.toSlice (GoString.ofSlice (encode u (Slice.ofList (List.replicate 26 0)))) =
    encode u (Slice.ofList (List.replicate 26 0)) := rfl
  unfold ULID.UnmarshalText
  dsimp only
  rw [hv, parse_ok _ _ (encode_size hd) h (by rw [ev0 hd]; exact first_ok _), decode_encode hu hd h]
  rfl

theorem ULID.Scan.correct : ULID.Scan.spec := by
  intro id src
  go_verify [ULID.Scan]
go_spec ULID.Scan.correct

end ulid
