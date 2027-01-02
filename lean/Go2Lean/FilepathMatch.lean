/-
Unix filepath.Match, Go 1.24.11. See internal/diff/filepathmatch_test.go.
A chunk extends up to the next unescaped star outside a class. Parse only
the current chunk, even on a mismatch. A later chunk may never be reached.
-/
import Go2Lean.Path

open Std.WP
namespace Go2Lean
namespace FilepathMatch

@[go_simp] def errBadPattern : Option Err :=
  errorsSentinel "path/filepath.ErrBadPattern" (GoString.ofString "syntax error in pattern")

private abbrev Bytes := List UInt8
private abbrev Ranges := List (Int32 × Int32)

private def rune (s : Bytes) : Int32 × Bytes :=
  let (r, w) := GoString.decodeAt (s.take 4).toArray 0
  (r, s.drop w)

/-- getEsc requires a following byte, even after the high end of a range. -/
private def endpoint (s : Bytes) : Option (Int32 × Bytes) := do
  let b :: bs := s | none
  guard (b != 45 && b != 93)
  let t := if b == 92 then bs else s
  let (r, w) := GoString.decodeAt (t.take 4).toArray 0
  guard (!(r == 0xfffd && w == 1) && !(t.drop w).isEmpty)
  return (r, t.drop w)

-- Each iteration consumes at least one byte. The closing ] needs one too.
private def ranges : Nat → Bytes → Ranges → Option (Ranges × Bytes)
  | 0, _, _ => none
  | n+1, s, acc => do
    if s.head? == some 93 && !acc.isEmpty then return (acc, s.drop 1)
    let (lo, t) ← endpoint s
    let (hi, rest) ← if t.head? == some 45 then endpoint (t.drop 1) else some (lo, t)
    ranges n rest ((lo, hi) :: acc)

private inductive Token where
  | literal (b : UInt8)
  | question
  | cls (neg : Bool) (rs : Ranges)

-- One step per token plus the terminating star or end. Only ranges and
-- escaped literals can consume a star as part of a token.
private def parse : Nat → Bytes → List Token → Option (List Token × Bytes)
  | 0, _, _ => none
  | n+1, s, acc => do
    let b :: bs := s | return (acc.reverse, [])
    if b == 42 then return (acc.reverse, s)
    if b == 63 then parse n bs (.question :: acc)
    else if b == 92 then
      let c :: cs := bs | none
      parse n cs (.literal c :: acc)
    else if b == 91 then
      let neg := bs.head? == some 94
      let (rs, rest) ← ranges n (if neg then bs.drop 1 else bs) []
      parse n rest (.cls neg rs :: acc)
    else parse n bs (.literal b :: acc)

private def consume : List Token → Bytes → Option Bytes
  | [], s => some s
  | _ :: _, [] => none
  | tok :: ts, b :: bs => do
    match tok with
    | .literal c => guard (b == c); consume ts bs
    | .question =>
      guard (b != 47)
      consume ts (rune (b :: bs)).2
    | .cls neg rs =>
      let (r, rest) := rune (b :: bs)
      guard (rs.any (fun (lo, hi) => lo ≤ r && r ≤ hi) != neg)
      consume ts rest

-- A star retries one byte at a time, even inside a UTF-8 sequence.
private def seek (ts : List Token) (star last : Bool) (s : Bytes) : Option Bytes := do
  if let some t := consume ts s then
    if !last || t.isEmpty then return t
  let b :: bs := s | none
  guard (star && b != 47)
  seek ts star last bs

-- At least one pattern byte per nonempty iteration, plus the empty case.
private def loop : Nat → Bytes → Bytes → Option Bool
  | 0, _, _ => none
  | _+1, [], s => some s.isEmpty
  | n+1, b :: bs, s => do
    let star := b == 42
    let p := (b :: bs).dropWhile (· == 42)
    if p.isEmpty then return !(s.contains 47)
    let (ts, rest) ← parse (n+1) p []
    let some t := seek ts star rest.isEmpty s | return false
    loop n rest t

def result (p s : GoString) : Bool × Option Err :=
  match loop (p.data.size + 1) p.data.toList s.data.toList with
  | none => (false, errBadPattern)
  | some ok => (ok, none)

end FilepathMatch

namespace Std

/-- [Go 1.24.11, path/filepath/match.go:44–233](https://github.com/golang/go/blob/go1.24.11/src/path/filepath/match.go#L44-L233).
Status: exact on Unix, with the standard sentinel unchanged. -/
def filepathMatch (p s : GoString) : GoM (Bool × Option Err) :=
  pure (FilepathMatch.result p s)

@[spec] theorem filepathMatch_spec (p s : GoString) :
    ⦃ True ⦄ filepathMatch p s ⦃ fun r => r = FilepathMatch.result p s ⦄ := by
  vcgen [filepathMatch]

end Std
end Go2Lean
