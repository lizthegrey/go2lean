-- A module of the user, with the words of a specification.
import Go2Lean

/-- `n` is a position in `a`, or its end. -/
def Bridge.within (n : Int) (a : Array UInt8) : Prop := 0 ≤ n ∧ n ≤ a.size

/-- `n` is half of the size of `a`. -/
def Bridge.half (n : Int) (a : Array UInt8) : Prop := n = a.size / 2
