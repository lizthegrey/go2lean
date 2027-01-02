/-
Standard padded encoding only, without strict trailing-bit checks.
[Go 1.24.11, encoding/base64](https://github.com/golang/go/blob/go1.24.11/src/encoding/base64/base64.go)
-/
import Go2Lean.Hex

open Std.WP
namespace Go2Lean
namespace Base64

def digit (n : UInt8) : UInt8 :=
  if n < 26 then n + 65 else if n < 52 then n + 71 else if n < 62 then n - 4
  else if n = 62 then 43 else 47

def value (c : UInt8) : Option UInt8 :=
  if 65 ≤ c ∧ c ≤ 90 then some (c - 65)
  else if 97 ≤ c ∧ c ≤ 122 then some (c - 71)
  else if 48 ≤ c ∧ c ≤ 57 then some (c + 4)
  else if c = 43 then some 62 else if c = 47 then some 63 else none

def encode : List UInt8 → List UInt8
  | [] => []
  | [a] => [digit (a >>> 2), digit ((a &&& 3) <<< 4), 61, 61]
  | [a,b] => [digit (a >>> 2), digit (((a &&& 3) <<< 4) ||| (b >>> 4)),
              digit ((b &&& 15) <<< 2), 61]
  | a :: b :: c :: rest =>
    digit (a >>> 2) :: digit (((a &&& 3) <<< 4) ||| (b >>> 4)) ::
    digit (((b &&& 15) <<< 2) ||| (c >>> 6)) :: digit (c &&& 63) :: encode rest

@[simp, go_simp] theorem length_encode (l : List UInt8) :
    (encode l).length = (l.length + 2) / 3 * 4 := by
  induction l using encode.induct <;> simp_all [encode] <;> omega

/-- Keep pending digits until the whole quantum, including padding, is valid. -/
inductive Pending where
  | start
  | one (a : UInt8)
  | two (a b : UInt8)
  | three (a b c : UInt8)
  | pad (a b : UInt8)
  | done

def credit : Pending → Nat
  | .one _ => 1
  | .two .. | .pad .. => 2
  | .three .. => 3
  | _ => 0

/-- The position counts CR and LF even when they separate padding bytes.
At EOF Go subtracts the number of digits, not the length of the raw suffix. -/
def decode : List UInt8 → Pending → Nat → List UInt8 × Option Nat
  | [], p, i => ([], match p with
    | .start | .done => none
    | .pad .. => some i
    | _ => some (i - credit p))
  | x :: xs, p, i =>
    if x = 10 ∨ x = 13 then decode xs p (i+1)
    else match p, value x with
    | .pad a b, _ =>
      if x = 61 then
        let r := decode xs .done (i+1)
        (((a <<< 2) ||| (b >>> 4)) :: r.1, r.2)
      else ([], some (i-1))
    | .start, some a => decode xs (.one a) (i+1)
    | .one a, some b => decode xs (.two a b) (i+1)
    | .two a b, some c => decode xs (.three a b c) (i+1)
    | .two a b, none => if x = 61 then decode xs (.pad a b) (i+1) else ([], some i)
    | .three a b c, d =>
      let u := (a <<< 2) ||| (b >>> 4)
      let v := (b <<< 4) ||| (c >>> 2)
      match d with
      | some z =>
        let r := decode xs .start (i+1)
        (u :: v :: ((c <<< 6) ||| z) :: r.1, r.2)
      | none =>
        if x = 61 then
          let r := decode xs .done (i+1)
          (u :: v :: r.1, r.2)
        else ([], some i)
    | _, _ => ([], some i)

theorem length_decode (xs : List UInt8) (p : Pending) (i : Nat) :
    (decode xs p i).1.length ≤ xs.length + credit p := by
  induction xs, p, i using decode.induct <;> simp_all [decode, credit] <;> omega

def failure : Option Nat → Option Err
  | none => none
  | some i => some (.val "encoding/base64.CorruptInputError" false [.int64 (Int64.ofNat i)] []
      (GoString.ofString ("illegal base64 data at input byte " ++ toString i)) none)

end Base64
namespace Std
open Base64

def base64EncodedLen (n : GoInt) : GoM GoInt := pure ((n + 2) / 3 * 4)

@[spec] theorem base64EncodedLen_spec (n : GoInt) :
    ⦃ True ⦄ base64EncodedLen n ⦃ fun r => r = (n + 2) / 3 * 4 ⦄ := by
  vcgen [base64EncodedLen]

def base64EncodeToString (src : Slice UInt8) : GoM GoString :=
  if h : (src.size + 2) / 3 * 4 < 2 ^ 63 then
    pure ⟨(encode src.data.toList).toArray, by simpa using h⟩
  else throw (.panic "out of memory")

@[spec] theorem base64EncodeToString_spec (src : Slice UInt8) :
    ⦃ (src.size + 2) / 3 * 4 < 2 ^ 63 ⦄ base64EncodeToString src
    ⦃ fun r => r.data.toList = encode src.data.toList ⦄ := by
  unfold base64EncodeToString
  split
  · vcgen <;> simp
  · vcgen; exfalso; simp_all

def base64Encode (dst src : Slice UInt8) : GoM (Slice UInt8) :=
  if h : (src.size + 2) / 3 * 4 ≤ dst.size then
    pure (overwrite dst (encode src.data.toList) (by simpa using h))
  else throw (.panic "index out of range")

@[spec] theorem base64Encode_spec (dst src : Slice UInt8) :
    ⦃ (src.size + 2) / 3 * 4 ≤ dst.size ⦄ base64Encode dst src
    ⦃ fun r => r.data.toList = encode src.data.toList ++
      dst.data.toList.drop ((src.size + 2) / 3 * 4) ∧ r.size = dst.size ⦄ := by
  unfold base64Encode
  split
  · have hd := overwrite_data dst (encode src.data.toList) (by simp_all)
    vcgen <;> first | simpa using hd.1 | exact hd.2
  · vcgen; exfalso; simp_all

def base64DecodeString (s : GoString) : GoM (Slice UInt8 × Option Err) :=
  let r := decode s.data.toList .start 0
  pure (⟨r.1.toArray, by
    have h := length_decode s.data.toList .start 0
    have := s.size_lt
    simp only [r, credit, List.size_toArray, Array.length_toList] at *
    omega⟩, failure r.2)

@[spec] theorem base64DecodeString_spec (s : GoString) :
    ⦃ True ⦄ base64DecodeString s
    ⦃ fun r => r.1.data.toList = (decode s.data.toList .start 0).1 ∧
      r.2 = failure (decode s.data.toList .start 0).2 ⦄ := by
  vcgen [base64DecodeString] <;> simp

end Std
end Go2Lean
