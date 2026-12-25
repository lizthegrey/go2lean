-- A module of the user with a name that is not an identifier of Lean.
import Go2Lean

/-- The first position is 0. -/
def TableSpec.first (a : Array Int64) : Prop := a.getD 0 0 = 0
