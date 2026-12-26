import Go2Lean.Ops

/-! The count of a shift. -/

open Std.WP

namespace Go2Lean

/-- The count of a Go shift `x << n` or `x >> n` with a signed `n`. It panics if `n` is negative. -/
def goShiftCount (n : Int) : GoM Nat :=
  if n < 0 then throw (.panic "negative shift amount") else pure n.toNat

@[spec] theorem goShiftCount_spec (n : Int) : ⦃ ¬ n < 0 ⦄ goShiftCount n ⦃ fun r => r = n.toNat ⦄ := by
  vcgen [goShiftCount] <;> omega

end Go2Lean
