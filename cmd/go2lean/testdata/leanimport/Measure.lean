import Go2Lean

/-- What is left to do. -/
def Measure.left (n i : Int) : Int := match n - i with
  | .ofNat k => k
  | .negSucc _ => 0
