/-
The Go2Lean monad.

A Go function `func F(...) T` becomes a Lean function `F : ... → GoM T`.
`GoM` is `Except GoError`: a function returns a value, or it stops with a panic
or with an exit (`os.Exit`, `log.Fatal`).

Proofs use the `Std.WP` program logic and the `vcgen` tactic. A Hoare triple
`⦃ P ⦄ F x ⦃ fun r => Q r ⦄` has the error postcondition `⊥`, thus it also
proves that `F x` does not panic.

Go `for cond { … }` loops become Lean `while cond invariant … decreasing … do …`
loops. The translator requires a `//lean:decreases` measure on each loop, so
each proof is a proof of total correctness: the loop terminates. The exception
is a loop of a function with `//lean:may_block` (issue #1140): it has an unknown
bound (`loopBound`), and the model stops with `GoError.blocked` when the loop
makes more turns than that. The contract of such a function permits that stop.

M0 has no heap. Stage C (issue #5) adds heap state to `GoM`.

A function that reads an input (`time.Now`, a file, a reader: issue #138)
runs in `GoIO`, which is `StateT World GoM`. The world counts the inputs that
the program has read, and each input is an `opaque` value of the count at its
call, so two calls give two values that a proof cannot equate.
-/
import Std.WP
import Go2Lean.SimpAttr

namespace Go2Lean

/-- The reasons that a Go program can stop. -/
inductive GoError where
  /-- A Go run-time panic, for example "index out of range". -/
  | panic (msg : String)
  /-- The program ends with `os.Exit(code)`, or with `log.Fatal` (code 1).
  It runs no deferred call and nothing catches it: a contract permits it
  with `//lean:may_panic`, as it permits a panic. -/
  | exit (code : Int)
  /-- A slice expression `a[lo:hi]` with `len(a) < hi`. Go returns a slice if
  `hi <= cap(a)` and panics if not, and the model has no capacity, so it does
  not know which. No contract permits it and nothing recovers it: a proof
  shows that `hi` is at most `len(a)`. `toErrIf` stops with it too: at a value
  that becomes an `error` and whose `Error` method can panic. -/
  | pastLen
  /-- The model stopped a loop with no `//lean:decreases` measure after
  `loopBound` turns. Only a contract with `//lean:may_block` permits it. It is
  not an event of the Go program, which can go on, return, or never end. -/
  | blocked
  /-- An operation on a `map[any]V` with a key whose equality the model does not
  know, or on a map that has one (issue #340): an error, a float, a pointer, an array or
  a slice. Go panics, or it goes on with a key that the model cannot compare. No contract
  permits it and nothing recovers it: a proof shows that each key is plain
  (`lean/Go2Lean/AnyMap.lean`). -/
  | otherKey
  deriving Repr, DecidableEq, Inhabited

/-- The error postcondition of `//lean:may_panic` for a function that reaches
a slice expression with an upper bound that can be more than the length, or an
operation on a `map[any]V`. -/
@[reducible] def GoError.mayPanic : GoError → Prop
  | .pastLen | .otherKey => False
  | _ => True

/-- The monad of a translated Go function. -/
abbrev GoM := Except GoError

/-- The number of turns after which the model stops a loop with no measure
(`//lean:may_block`, issue #1140). It is `opaque`: a proof does not know it, so
a contract is proved for each bound. A Go run that returns makes a finite number
of turns, so there is a bound with which the model makes the same run, and the
contract is true of its result. For a run that never returns the contract says
nothing. The value here is only for the compiled model (`go2lean run-diff` and
`go2lean refute`): a result that it gives is that of each larger bound. -/
opaque loopBound : Nat := 10000

/-- A turn of a loop with no measure: `n` is the number of turns that are left. -/
def loopTurn (n : Nat) : GoM Nat :=
  match n with
  | 0 => throw .blocked
  | n + 1 => pure n

/-- The zero value of a Go function value is nil, and a call of a nil
function panics. Lean's instance for a function type would give a
function that returns the zero value of the result, so this one comes
first: `default` in a slice, a map (`m[k]` of a missing key) or a
structure is the nil function. A function of more parameters is a
function that gives a function, and gets this instance at the end. -/
instance (priority := high) instInhabitedGoFunc {α β : Type} : Inhabited (α → GoM β) :=
  ⟨fun _ => throw (.panic "call of a nil function")⟩

/-- A Go function value is an `Option` of a Lean function, and `none` is nil
(issue #241). A program tells nil from another function with `f.isNone` and
`f.isSome`. A call of a nil function panics, as in Go. `GoFunc.call0` to
`GoFunc.call4` are the calls, for the number of parameters (the call of a
function with no parameter passes `()`): a `match` that `vcgen` reduces for a
function that is known (`some g`) and splits for one that is not. The panic of
`none` is the `default` of the function type above. -/
@[spec] def GoFunc.call0 {β : Type} (f : Option (Unit → GoM β)) : GoM β :=
  match f with
  | some g => g ()
  | none => throw (.panic "call of a nil function")

@[spec] def GoFunc.call1 {α β : Type} (f : Option (α → GoM β)) (a : α) : GoM β :=
  match f with
  | some g => g a
  | none => throw (.panic "call of a nil function")

@[spec] def GoFunc.call2 {α β γ : Type} (f : Option (α → β → GoM γ)) (a : α) (b : β) : GoM γ :=
  match f with
  | some g => g a b
  | none => throw (.panic "call of a nil function")

@[spec] def GoFunc.call3 {α β γ δ : Type} (f : Option (α → β → γ → GoM δ)) (a : α) (b : β) (c : γ) : GoM δ :=
  match f with
  | some g => g a b c
  | none => throw (.panic "call of a nil function")

@[spec] def GoFunc.call4 {α β γ δ ε : Type} (f : Option (α → β → γ → δ → GoM ε)) (a : α) (b : β) (c : γ)
    (d : δ) : GoM ε :=
  match f with
  | some g => g a b c d
  | none => throw (.panic "call of a nil function")

@[simp, go_simp] theorem GoFunc.call0_some {β : Type} (g : Unit → GoM β) :
    GoFunc.call0 (some g) = g () := rfl

@[simp, go_simp] theorem GoFunc.call1_some {α β : Type} (g : α → GoM β) (a : α) :
    GoFunc.call1 (some g) a = g a := rfl

@[simp, go_simp] theorem GoFunc.call2_some {α β γ : Type} (g : α → β → GoM γ) (a : α) (b : β) :
    GoFunc.call2 (some g) a b = g a b := rfl

@[simp, go_simp] theorem GoFunc.call3_some {α β γ δ : Type} (g : α → β → γ → GoM δ) (a : α) (b : β)
    (c : γ) : GoFunc.call3 (some g) a b c = g a b c := rfl

@[simp, go_simp] theorem GoFunc.call4_some {α β γ δ ε : Type} (g : α → β → γ → δ → GoM ε) (a : α)
    (b : β) (c : γ) (d : δ) : GoFunc.call4 (some g) a b c d = g a b c d := rfl

/-- The Lean function of a function value, for a function of the library that
takes one (issue #241). Calling `none` panics. -/
def GoFunc.get {F : Type} [Inhabited F] : Option F → F
  | some g => g
  | none => default

/-- The zero value of a function value, a missing key of a map, is nil. -/
@[simp] theorem GoFunc.default_eq_none {F : Type} : (default : Option F) = none := rfl

@[simp, go_simp] theorem GoFunc.get_apply1 {α β : Type} (f : Option (α → GoM β)) (a : α) :
    GoFunc.get f a = GoFunc.call1 f a := by
  cases f <;> rfl

@[simp, go_simp] theorem GoFunc.get_apply2 {α β γ : Type} (f : Option (α → β → GoM γ)) (a : α)
    (b : β) : GoFunc.get f a b = GoFunc.call2 f a b := by
  cases f <;> rfl

@[simp, go_simp] theorem GoFunc.get_apply3 {α β γ δ : Type} (f : Option (α → β → γ → GoM δ)) (a : α)
    (b : β) (c : γ) : GoFunc.get f a b c = GoFunc.call3 f a b c := by
  cases f <;> rfl

@[simp] theorem GoFunc.get_some {F : Type} [Inhabited F] (g : F) : GoFunc.get (some g) = g := rfl

/-- The inputs that the program has read so far (issue #138): `tick` is the
number of calls of an input. An input model reads the tick and adds one
(`World.fresh`), and its value is an `opaque` function of the tick. Two calls
in one run have two ticks, so a proof cannot show that they give the same
value, as Go can give two. A contract holds for each world at the call, so
it holds for each value of each input. -/
structure World where
  tick : Nat := 0
  deriving Repr, Inhabited

/-- The monad of a Go function that reads an input, directly or through a
call (issue #138). A call of a `GoM` function in it is lifted. -/
abbrev GoIO := StateT World GoM

/-- The tick of a new call of an input. -/
def World.fresh : GoIO Nat := modifyGet fun w => (w.tick, { w with tick := w.tick + 1 })

/-- The world at the start of the init functions of the package `pkg`. It is not
known, so a proof cannot equate an input that they read with one of another
package, or with one that a function reads later. -/
opaque World.init (pkg : String) : World := {}

/-- The init functions of the package `pkg`, which run one time, one after the
other, from an unknown world (issue #1578). -/
def GoIO.runInit {α : Type} (pkg : String) (x : GoIO α) : GoM α := do
  return (← x.run (World.init pkg)).1

/-- The compiled code of a model whose Lean value is not Go's (issue #144): the
witness of an `opaque` value that a proof does not know (`parseDurationValue`,
`nowTime`, a trusted function), or a stand-in that the compiled model uses in
place of a value that the proofs do not know (`GoMap.order`, `shared`). It gives
`x ()`, and it prints the line `GO2LEAN-PLACEHOLDER name` on the standard error
(`dbgTrace`). `go2lean refute` reads the line: a result that reaches such a value
is the result of the stand-in, and not what Go gives, so `refute` does not decide
the contract with it. The kernel never sees this code: it cannot open an `opaque`
definition. -/
def placeholder {α : Type} (name : String) (x : Unit → α) : α :=
  dbgTrace ("GO2LEAN-PLACEHOLDER " ++ name) x

/-- `placeholder` for the stand-in of an input at the tick `k` (a reader, a
file, the clock, a writer, the logger). A stand-in that ignores its arguments
is a closed term, which the compiler computes once, so the line would be
printed for the first call only. The test of `k` keeps it apart for each
tick, so `go2lean run-diff` knows each call that read an input (issue #660).
The text is the same for each `k`. -/
@[noinline] def placeholderAt {α : Type} (name : String) (k : Nat) (x : Unit → α) : α :=
  dbgTrace ("GO2LEAN-PLACEHOLDER " ++ name ++ (if k == 0xFFFFFFFFFFFFFFFFFFFF then " " else "")) x

unsafe def placeholderOnImpl {α β : Type} (name : String) (arg : β) (x : Unit → α) : α :=
  dbgTrace ("GO2LEAN-PLACEHOLDER " ++ name ++ (if ptrAddrUnsafe arg == 0 then " " else "")) x

/-- `placeholder` for the stand-in of a model at the arguments `arg` (a tuple
of them), when the stand-in itself does not use them (`parseFloatValue`,
`erfValue`). Such a stand-in is a closed term, which the compiler computes
once, when the program starts, so the line would be printed before any call
and `go2lean run-diff` could not tell which calls reached it. The compiled
code reads the address of `arg`, so it is computed, and printed, at each call
(issue #660). The text is the same for each `arg`; the value is `x ()`. -/
@[implemented_by placeholderOnImpl]
def placeholderOn {α β : Type} (name : String) (_arg : β) (x : Unit → α) : α :=
  placeholder name x

end Go2Lean

namespace Go2Lean

open Std.WP

/-- Soundness: if the triple is proved and the precondition is true, then the
function returns a value (it does not panic), and the postcondition is true
for that value. This connects a proof to what the program does. -/
theorem GoM.ok_of_triple {α : Type} {x : GoM α} {P : Prop} {Q : α → Prop}
    (h : ⦃ P ⦄ x ⦃ Q ⦄) (hp : P) : ∃ r, x = .ok r ∧ Q r := by
  have hf := WP.wp_monotone_bot (x := x) (eposts := fun _ => False) (h.le_wp hp)
  have := Except.of_eq_wp (prog := x) rfl
    (fun r => match r with | .ok a => Q a | .error _ => False) hf
  cases x with
  | ok a => exact ⟨a, rfl, this⟩
  | error e => exact this.elim

/-! Refutations (`go2lean refute`): a triple is false if its precondition is
true and the program panics, or returns a value for which the postcondition
is false. `decide` computes `GoM.refutes` for a concrete input. -/

/-- `x` panics, or returns a value for which `Q` is false. -/
def GoM.refutes {α : Type} (x : GoM α) (Q : α → Prop) [DecidablePred Q] : Bool :=
  match x with
  | .ok r => !decide (Q r)
  | .error _ => true

/-- `x` returns a value for which `Q` is false (a panic is not enough:
the contract has `//lean:may_panic`). -/
def GoM.refutesOk {α : Type} (x : GoM α) (Q : α → Prop) [DecidablePred Q] : Bool :=
  match x with
  | .ok r => !decide (Q r)
  | .error _ => false

/-- `x` panics, or returns a value for which `Q` is false. A stop at the
bound of a loop is not enough: the contract has `//lean:may_block`. -/
def GoM.refutesReturn {α : Type} (x : GoM α) (Q : α → Prop) [DecidablePred Q] : Bool :=
  match x with
  | .ok r => !decide (Q r)
  | .error .blocked => false
  | .error _ => true

/-- `loopTurn` counts down, or it stops at the bound. -/
@[spec] theorem loopTurn_spec (n : Nat) :
    ⦃ True ⦄ loopTurn n ⦃ fun m => m < n; fun e => e = .blocked ⦄ := by
  cases n <;> vcgen [loopTurn]
  omega

/-- What `//lean:may_block` permits: the function returns a value for which the
postcondition is true, or the model stops at the bound of a loop. It does not
panic. -/
theorem GoM.ok_or_blocked_of_triple {α : Type} {x : GoM α} {P : Prop} {Q : α → Prop}
    (h : ⦃ P ⦄ x ⦃ Q; fun e => e = .blocked ⦄) (hp : P) :
    (∃ r, x = .ok r ∧ Q r) ∨ x = .error .blocked := by
  have := Except.of_eq_wp (prog := x) rfl
    (fun r => match r with | .ok a => Q a | .error e => e = .blocked) (h.le_wp hp)
  cases x with
  | ok a => exact .inl ⟨a, rfl, this⟩
  | error e => exact .inr (congrArg _ this)

/-- A triple is false if its precondition is true and `GoM.refutes` is. -/
theorem GoM.not_triple {α : Type} {x : GoM α} {P : Prop} {Q : α → Prop} [DecidablePred Q]
    (h : ⦃ P ⦄ x ⦃ Q ⦄) (hp : P) (hx : GoM.refutes x Q = true) : False := by
  obtain ⟨r, hr, hq⟩ := GoM.ok_of_triple h hp
  subst hr
  simp [GoM.refutes, hq] at hx

/-- A triple with an error postcondition (`//lean:may_panic`) is false if
its precondition is true and `GoM.refutesOk` is. -/
theorem GoM.not_triple_mayPanic {α : Type} {x : GoM α} {P : Prop} {Q : α → Prop}
    {E : GoError → Prop} [DecidablePred Q]
    (h : ⦃ P ⦄ x ⦃ Q; E ⦄) (hp : P) (hx : GoM.refutesOk x Q = true) : False := by
  have := Except.of_eq_wp (prog := x) rfl
    (fun r => match r with | .ok a => Q a | .error e => E e) (h.le_wp hp)
  cases x with
  | ok a => simp [GoM.refutesOk, this] at hx
  | error e => simp [GoM.refutesOk] at hx

/-- A triple with the error postcondition of `//lean:may_block` is false if its
precondition is true and `GoM.refutesReturn` is. -/
theorem GoM.not_triple_mayBlock {α : Type} {x : GoM α} {P : Prop} {Q : α → Prop} [DecidablePred Q]
    (h : ⦃ P ⦄ x ⦃ Q; fun e => e = .blocked ⦄) (hp : P) (hx : GoM.refutesReturn x Q = true) :
    False := by
  rcases GoM.ok_or_blocked_of_triple h hp with ⟨r, hr, hq⟩ | hr
  · subst hr
    simp [GoM.refutesReturn, hq] at hx
  · subst hr
    simp [GoM.refutesReturn] at hx

/-- Soundness for `GoIO`: if the triple is proved and the precondition is
true, then the function returns a value from each world, and the
postcondition is true for it. -/
theorem GoIO.ok_of_triple {α : Type} {x : GoIO α} {P : Prop} {Q : α → Prop}
    (h : ⦃ fun _ => P ⦄ x ⦃ fun r _ => Q r ⦄) (hp : P) (w : World) :
    ∃ r, x.run' w = .ok r ∧ Q r := by
  have h1 := h.le_wp w hp
  rw [StateT.wp_apply_eq] at h1
  obtain ⟨r, hr, hq⟩ :=
    GoM.ok_of_triple (x := x.run w) (P := True) (Q := fun p => Q p.1) ⟨fun _ => h1⟩ trivial
  refine ⟨r.1, ?_, hq⟩
  change (fun p => p.1) <$> x.run w = _
  rw [hr]; rfl

/-- A triple of a `GoIO` function is false if its precondition is true and
the function panics, or returns a value for which the postcondition is
false, from one world. -/
theorem GoIO.not_triple {α : Type} {x : GoIO α} {P : Prop} {Q : α → Prop} [DecidablePred Q]
    (h : ⦃ fun _ => P ⦄ x ⦃ fun r _ => Q r ⦄) (hp : P) (w : World)
    (hx : GoM.refutes (x.run' w) Q = true) : False := by
  obtain ⟨r, hr, hq⟩ := GoIO.ok_of_triple h hp w
  rw [hr] at hx
  simp [GoM.refutes, hq] at hx

/-- The same, with an error postcondition (`//lean:may_panic`): the function
returns a value for which the postcondition is false. -/
theorem GoIO.not_triple_mayPanic {α : Type} {x : GoIO α} {P : Prop} {Q : α → Prop}
    {E : GoError → Prop} [DecidablePred Q]
    (h : ⦃ fun _ => P ⦄ x ⦃ fun r _ => Q r; E ⦄) (hp : P) (w : World)
    (hx : GoM.refutesOk (x.run' w) Q = true) : False := by
  have h1 := h.le_wp w hp
  rw [StateT.wp_apply_eq] at h1
  have := Except.of_eq_wp (prog := x.run w) rfl
    (fun r => match r with | .ok a => Q a.1 | .error e => E e) h1
  change GoM.refutesOk ((fun p => p.1) <$> x.run w) Q = true at hx
  cases hr : x.run w with
  | ok a =>
    rw [hr] at this hx
    have hq : Q a.1 := this
    have : ((fun p => p.1) <$> (Except.ok a : GoM (α × World))) = .ok a.1 := rfl
    rw [this] at hx
    simp [GoM.refutesOk, hq] at hx
  | error e =>
    rw [hr] at hx
    have : ((fun p => p.1) <$> (Except.error e : GoM (α × World))) = .error e := rfl
    rw [this] at hx
    simp [GoM.refutesOk] at hx

/-- `GoM.refutesReturn` of a run in a state monad, with its last state left out. -/
theorem GoM.refutesReturn_run' {σ α : Type} {x : StateT σ GoM α} {Q : α → Prop} [DecidablePred Q]
    {s : σ} (hx : GoM.refutesReturn (x.run' s) Q = true) :
    GoM.refutesReturn (x.run s) (fun p => Q p.1) = true := by
  change GoM.refutesReturn ((fun p => p.1) <$> x.run s) Q = true at hx
  cases hr : x.run s with
  | ok a => rw [hr] at hx; exact hx
  | error e => rw [hr] at hx; cases e <;> exact hx

/-- The same, with the error postcondition of `//lean:may_block`. -/
theorem GoIO.not_triple_mayBlock {α : Type} {x : GoIO α} {P : Prop} {Q : α → Prop} [DecidablePred Q]
    (h : ⦃ fun _ => P ⦄ x ⦃ fun r _ => Q r; fun e => e = .blocked ⦄) (hp : P) (w : World)
    (hx : GoM.refutesReturn (x.run' w) Q = true) : False := by
  have h1 := h.le_wp w hp
  rw [StateT.wp_apply_eq] at h1
  exact GoM.not_triple_mayBlock (x := x.run w) (P := True) (Q := fun p => Q p.1)
    ⟨fun _ => h1⟩ trivial (GoM.refutesReturn_run' hx)

end Go2Lean
