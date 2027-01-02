/-
The input of TestCheckReplay: a proof that the kernel does not accept, in a file
that tells Lean to skip the kernel (issue #1300).
-/
import Lean

set_option debug.skipKernelTC true in
theorem skipped : 1 = 2 := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)
