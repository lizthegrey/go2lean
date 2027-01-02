/-
`recover`, and what a contract says of a panic.

`//lean:on_panic C` permits a function to panic, and says that `C` is true if
it does. The error postcondition of its contract is `GoError.onPanic C`.

The model of `defer f(&err)` with a function `f` that calls `recover()` is a
`match` on `GoM.recovering body`: the result of the body, or `none` if it
panicked. Then `f` runs, outside `recovering`, so a panic of `f` itself is not
caught. `GoM` keeps no memory of a call that panics, so what the body wrote
before the panic is unknown (`GoM.lost`).
-/
import Go2Lean.Shift
import Go2Lean.Sub
import Go2Lean.Tactic

open Std.WP

namespace Go2Lean

/-- The error postcondition of `//lean:on_panic C`: `C` is true if the function
panics, and it does not end the program (`os.Exit`), which nothing recovers.
A function with it has no loop that can stop at its bound (`//lean:may_block`). -/
@[reducible] def GoError.onPanic (C : Prop) : GoError → Prop
  | .panic _ => C
  | _ => False

/-- The error postcondition of a body whose panics are recovered: `C` for a
panic, and `E` for an exit, a slice past its length, or a stop at the bound of a
loop. -/
@[reducible] def GoError.recovered (C : Prop) (E : GoError → Prop) : GoError → Prop
  | .panic _ => C
  | e => E e

/-- Run the body of a Go function that has a deferred call of `recover()`: its
result, or `none` if it panicked. An exit is not a panic: it ends the program.
Nor is a stop at the bound of a loop: Go is still in the loop. -/
def GoM.recovering {α : Type} (x : GoM α) : GoM (Option α) :=
  match x with
  | .ok a => .ok (some a)
  | .error (.panic _) => .ok none
  | .error e => .error e

@[spec] theorem GoM.recovering_spec {α : Type} (x : GoM α) (Q : Option α → Prop)
    (E : GoError → Prop) :
    ⦃ wp x (fun a => Q (some a)) (GoError.recovered (Q none) E) ⦄ GoM.recovering x ⦃ Q; E ⦄ := by
  apply Triple.intro
  intro h
  have := Except.of_eq_wp (prog := x) rfl
    (fun r => match r with
      | .ok a => Q (some a)
      | .error e => GoError.recovered (Q none) E e) h
  cases x with
  | ok a => exact (by vcgen : ⦃ Q (some a) ⦄ (pure (some a) : GoM (Option α)) ⦃ Q; E ⦄).le_wp this
  | error e =>
    cases e with
    | panic s => exact (by vcgen : ⦃ Q none ⦄ (pure none : GoM (Option α)) ⦃ Q; E ⦄).le_wp this
    | exit c =>
      exact (by vcgen : ⦃ E (.exit c) ⦄ (throw (.exit c) : GoM (Option α)) ⦃ Q; E ⦄).le_wp this
    | pastLen =>
      exact (by vcgen : ⦃ E .pastLen ⦄ (throw .pastLen : GoM (Option α)) ⦃ Q; E ⦄).le_wp this
    | blocked =>
      exact (by vcgen : ⦃ E .blocked ⦄ (throw .blocked : GoM (Option α)) ⦃ Q; E ⦄).le_wp this
    | otherKey =>
      exact (by vcgen : ⦃ E .otherKey ⦄ (throw .otherKey : GoM (Option α)) ⦃ Q; E ⦄).le_wp this

/-- The value of a place that a function wrote before it panicked: unknown. It
depends on the place and on the arguments of the call, so two reads of one
place are equal, and nothing says what it is. The compiled stand-in prints
"lost memory " before the place, so `go2lean run-diff` knows that a panic of the
model after it can come from the stand-in. -/
opaque GoM.lost {α β : Type} [Inhabited α] (place : String) (args : β) : α :=
  placeholderOn ("lost memory " ++ place) args fun _ => default

/-- A slice that a function wrote before it panicked: the elements are unknown.
The function cannot change the length that its caller has. -/
def Slice.lost {α β : Type} [Inhabited α] (place : String) (args : β) (a : Slice α) : Slice α :=
  ⟨Array.ofFn (n := a.size) fun i => GoM.lost place (args, i.val), by simp [a.size_lt]⟩

@[simp, go_simp] theorem Slice.lost_data_size {α β : Type} [Inhabited α] (place : String) (args : β)
    (a : Slice α) : (Slice.lost place args a).data.size = a.data.size := by
  simp [Slice.lost]

/-- The world after a panic of a function that read inputs: the model does not
know how many. The tick is larger than the one at the call, so no two calls in
one run start from the same tick. -/
def World.lost (place : String) (w : World) : World :=
  { tick := w.tick + 1 + GoM.lost place w.tick }

/-- `GoM.recovering` for a body that reads an input, or calls a function that
can (`//lean:trusted`, assembly). -/
def GoIO.recovering {α : Type} (place : String) (x : GoIO α) : GoIO (Option α) := fun w =>
  match x.run w with
  | .ok (a, w') => .ok (some a, w')
  | .error (.panic _) => .ok (none, World.lost place w)
  | .error e => .error e

@[spec] theorem GoIO.recovering_spec {α : Type} (place : String) (x : GoIO α)
    (Q : Option α → World → Prop) (E : GoError → Prop) :
    ⦃ fun w => wp x (fun a w' => Q (some a) w')
        (GoError.recovered (Q none (World.lost place w)) E) w ⦄
    GoIO.recovering place x ⦃ Q; E ⦄ := by
  constructor
  intro w h
  rw [StateT.wp_apply_eq] at h ⊢
  have := Except.of_eq_wp (prog := x.run w) rfl
    (fun r => match r with
      | .ok a => Q (some a.1) a.2
      | .error e => GoError.recovered (Q none (World.lost place w)) E e) h
  change wp (match x.run w with
    | .ok (a, w') => .ok (some a, w')
    | .error (.panic _) => .ok (none, World.lost place w)
    | .error e => .error e : GoM (Option α × World)) _ _
  cases hx : x.run w with
  | ok a =>
    rw [hx] at this
    exact (by vcgen; assumption : ⦃ Q (some a.1) a.2 ⦄ (pure (some a.1, a.2) : GoM (Option α × World))
      ⦃ fun p => Q p.1 p.2; E ⦄).le_wp this
  | error e =>
    rw [hx] at this
    cases e with
    | panic s =>
      exact (by vcgen; assumption : ⦃ Q none (World.lost place w) ⦄
        (pure (none, World.lost place w) : GoM (Option α × World))
        ⦃ fun p => Q p.1 p.2; E ⦄).le_wp this
    | exit c =>
      exact (by vcgen : ⦃ E (.exit c) ⦄ (throw (.exit c) : GoM (Option α × World))
        ⦃ fun p => Q p.1 p.2; E ⦄).le_wp this
    | pastLen =>
      exact (by vcgen : ⦃ E .pastLen ⦄ (throw .pastLen : GoM (Option α × World))
        ⦃ fun p => Q p.1 p.2; E ⦄).le_wp this
    | blocked =>
      exact (by vcgen : ⦃ E .blocked ⦄ (throw .blocked : GoM (Option α × World))
        ⦃ fun p => Q p.1 p.2; E ⦄).le_wp this
    | otherKey =>
      exact (by vcgen : ⦃ E .otherKey ⦄ (throw .otherKey : GoM (Option α × World))
        ⦃ fun p => Q p.1 p.2; E ⦄).le_wp this

/-! ## The operations that can panic

The spec of `a[i]` in `Slice.lean` has the precondition that `i` is in range,
so a proof with it shows that there is no panic. `go_verify_panic` uses these
specs in its place: each has two paths, the value, and the panic. -/

/-- The two paths of an operation that stops with `e` exactly if `P` is false. -/
theorem GoM.triple_stops {α : Type} {x : GoM α} {P : Prop} {R : α → Prop} {e : GoError}
    (h : ⦃ P ⦄ x ⦃ R ⦄) (hn : ¬ P → x = throw e) (Q : α → Prop) (E : GoError → Prop) :
    ⦃ (P → ∀ r, R r → Q r) ∧ (¬ P → E e) ⦄ x ⦃ Q; E ⦄ := by
  apply Triple.intro
  intro ⟨hq, he⟩
  by_cases hp : P
  · obtain ⟨r, hr, hR⟩ := GoM.ok_of_triple h hp
    subst hr
    exact (by vcgen : ⦃ Q r ⦄ (pure r : GoM α) ⦃ Q; E ⦄).le_wp (hq hp r hR)
  · rw [hn hp]
    exact (by vcgen : ⦃ E e ⦄ (throw e : GoM α) ⦃ Q; E ⦄).le_wp (he hp)

/-- `GoM.triple_stops` for an operation that panics. -/
theorem GoM.triple_panics {α : Type} {x : GoM α} {P : Prop} {R : α → Prop} {msg : String}
    (h : ⦃ P ⦄ x ⦃ R ⦄) (hn : ¬ P → x = throw (.panic msg)) (Q : α → Prop) (E : GoError → Prop) :
    ⦃ (P → ∀ r, R r → Q r) ∧ (¬ P → E (.panic msg)) ⦄ x ⦃ Q; E ⦄ :=
  GoM.triple_stops h hn Q E

/-- The three paths of a slice expression with the bounds `lo` and `hi`: the
value, the panic, and a bound that is more than the length. -/
theorem Slice.triple_outOfRange {α β : Type} {a : Slice α} {lo hi : GoInt} {x : GoM β} {P : Prop}
    {R : β → Prop} {msg : String} (h : ⦃ P ⦄ x ⦃ R ⦄) (hn : ¬ P → x = throw (a.outOfRange lo hi msg))
    (Q : β → Prop) (E : GoError → Prop) :
    ⦃ (P → ∀ r, R r → Q r) ∧
      (¬ P → ¬ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ a.size < hi.toInt) → E (.panic msg)) ∧
      (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ a.size < hi.toInt → ¬ P → E .pastLen) ⦄ x ⦃ Q; E ⦄ := by
  apply Triple.intro
  intro ⟨hq, he, hl⟩
  refine (GoM.triple_stops h hn Q E).le_wp ⟨hq, fun hp => ?_⟩
  unfold Slice.outOfRange
  split
  · exact hl ‹_› hp
  · exact he hp ‹_›

section
variable {α : Type} [Inhabited α]

theorem Slice.get_panics (a : Slice α) (i : GoInt) (Q : α → Prop) (E : GoError → Prop) :
    ⦃ (0 ≤ i.toInt ∧ i.toInt < a.size → Q (a.at! i.toInt.toNat)) ∧
      (¬ (0 ≤ i.toInt ∧ i.toInt < a.size) → E (.panic "index out of range")) ⦄ a.get i ⦃ Q; E ⦄ := by
  have := GoM.triple_panics (Slice.get_spec a i) (msg := "index out of range")
    (fun h => by simp only [Slice.get, ite_eq_right h]) Q E
  simpa using this

theorem Slice.set_panics (a : Slice α) (i : GoInt) (v : α) (Q : Slice α → Prop)
    (E : GoError → Prop) :
    ⦃ (0 ≤ i.toInt ∧ i.toInt < a.size →
          ∀ r : Slice α, (r.size = a.size ∧ ∀ k : Nat, r.at! k = if k = i.toInt.toNat then v else a.at! k) → Q r) ∧
      (¬ (0 ≤ i.toInt ∧ i.toInt < a.size) → E (.panic "index out of range")) ⦄
    a.set i v ⦃ Q; E ⦄ :=
  GoM.triple_panics (Slice.set_spec a i v) (msg := "index out of range")
    (fun h => by simp only [Slice.set, ite_eq_right h]) Q E

theorem Slice.swap_panics (a : Slice α) (i j : GoInt) (Q : Slice α → Prop)
    (E : GoError → Prop) :
    ⦃ ((0 ≤ i.toInt ∧ i.toInt < a.size) ∧ (0 ≤ j.toInt ∧ j.toInt < a.size) →
          ∀ r : Slice α, (r.size = a.size ∧
        (∀ k : Nat, r.at! k = if k = i.toInt.toNat then a.at! j.toInt.toNat
          else if k = j.toInt.toNat then a.at! i.toInt.toNat else a.at! k) ∧
        r.data.toList.Perm a.data.toList) → Q r) ∧
      (¬ ((0 ≤ i.toInt ∧ i.toInt < a.size) ∧ (0 ≤ j.toInt ∧ j.toInt < a.size)) → E (.panic "index out of range")) ⦄
    a.swap i j ⦃ Q; E ⦄ :=
  GoM.triple_panics (Slice.swap_spec a i j) (msg := "index out of range")
    (fun h => by simp only [Slice.swap, dite_eq_right h]) Q E

theorem Slice.make_panics (n : GoInt) (Q : Slice α → Prop) (E : GoError → Prop) :
    ⦃ (0 ≤ n.toInt →
          ∀ r : Slice α, ((r.size : Int) = n.toInt ∧ ∀ k : Nat, r.at! k = default) → Q r) ∧
      (¬ (0 ≤ n.toInt) → E (.panic "makeslice: len out of range")) ⦄
    (Slice.make n : GoM (Slice α)) ⦃ Q; E ⦄ :=
  GoM.triple_panics (Slice.make_spec (α := α) n) (msg := "makeslice: len out of range")
    (fun h => by simp only [Slice.make, dite_eq_right h]) Q E

theorem Slice.slice_panics (a : Slice α) (lo hi : GoInt) (Q : Slice α → Prop)
    (E : GoError → Prop) :
    ⦃ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size →
          ∀ r : Slice α, ((r.size : Int) = hi.toInt - lo.toInt ∧
        ∀ k : Nat, k < r.size → r.at! k = a.at! (lo.toInt.toNat + k)) → Q r) ∧
      (¬ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size) →
        ¬ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ a.size < hi.toInt) → E (.panic "slice bounds out of range")) ∧
      (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ a.size < hi.toInt → E .pastLen) ⦄
    a.slice lo hi ⦃ Q; E ⦄ := by
  refine Triple.intro fun ⟨hq, he, hl⟩ => ?_
  exact (Slice.triple_outOfRange (Slice.slice_spec a lo hi)
    (fun h => by simp only [Slice.slice, ite_eq_right h]) Q E).le_wp ⟨hq, he, fun h _ => hl h⟩

theorem Slice.extract_panics (a : Slice α) (lo hi : GoInt) (Q : Slice α → Prop)
    (E : GoError → Prop) :
    ⦃ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size →
          ∀ r : Slice α, ((r.size : Int) = hi.toInt - lo.toInt ∧
        ∀ k : Nat, k < r.size → r.at! k = a.at! (lo.toInt.toNat + k)) → Q r) ∧
      (¬ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size) →
        ¬ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ a.size < hi.toInt) → E (.panic "slice bounds out of range")) ∧
      (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ a.size < hi.toInt → E .pastLen) ⦄
    a.extract lo hi ⦃ Q; E ⦄ := by
  refine Triple.intro fun ⟨hq, he, hl⟩ => ?_
  exact (Slice.triple_outOfRange (Slice.extract_spec a lo hi)
    (fun h => by simp only [Slice.extract, Slice.slice, ite_eq_right h]) Q E).le_wp ⟨hq, he, fun h _ => hl h⟩

theorem Slice.slice3_panics (a : Slice α) (lo hi max : GoInt) (Q : Slice α → Prop)
    (E : GoError → Prop) :
    ⦃ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ max.toInt ∧ max.toInt ≤ a.size →
          ∀ r : Slice α, ((r.size : Int) = hi.toInt - lo.toInt ∧
        ∀ k : Nat, k < r.size → r.at! k = a.at! (lo.toInt.toNat + k)) → Q r) ∧
      (¬ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ max.toInt ∧ max.toInt ≤ a.size) →
        ¬ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ max.toInt ∧ a.size < max.toInt) →
        E (.panic "slice bounds out of range")) ∧
      (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ max.toInt ∧ a.size < max.toInt →
        E .pastLen) ⦄
    a.slice3 lo hi max ⦃ Q; E ⦄ := by
  refine Triple.intro fun ⟨hq, he, hl⟩ => ?_
  by_cases hp : 0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ max.toInt ∧ a.size < max.toInt
  · exact (GoM.triple_stops (Slice.slice3_spec a lo hi max) (e := .pastLen)
      (fun _ => by
        simp only [Slice.slice3, Slice.outOfRange]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]) Q E).le_wp
      ⟨hq, fun _ => hl hp⟩
  · exact (GoM.triple_panics (Slice.slice3_spec a lo hi max) (msg := "slice bounds out of range")
      (fun h => by
        simp only [Slice.slice3, Slice.slice, Slice.outOfRange]
        split
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · split
          · rw [ite_eq_right (by omega)]
          · rfl) Q E).le_wp ⟨hq, fun h => he h hp⟩

omit [Inhabited α] in
theorem Slice.partIdx_panics (a : Slice α) (lo hi k : GoInt) (Q : GoInt → Prop)
    (E : GoError → Prop) :
    ⦃ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size ∧ 0 ≤ k.toInt ∧
        k.toInt < hi.toInt - lo.toInt →
          ∀ r : GoInt, (r.toInt = lo.toInt + k.toInt) → Q r) ∧
      (¬ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size ∧ 0 ≤ k.toInt ∧
        k.toInt < hi.toInt - lo.toInt) →
        ¬ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ a.size < hi.toInt) → E (.panic "index out of range")) ∧
      (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ a.size < hi.toInt → E .pastLen) ⦄
    a.partIdx lo hi k ⦃ Q; E ⦄ := by
  refine Triple.intro fun ⟨hq, he, hl⟩ => ?_
  exact (Slice.triple_outOfRange (Slice.partIdx_spec a lo hi k)
    (fun h => by simp only [Slice.partIdx, ite_eq_right h]) Q E).le_wp ⟨hq, he, fun h _ => hl h⟩

omit [Inhabited α] in
theorem Slice.within_panics (a : Slice α) (hi : GoInt) (Q : GoInt → Prop) (E : GoError → Prop) :
    ⦃ (hi.toInt ≤ a.size → Q hi) ∧
      (¬ (hi.toInt ≤ a.size) → E (.panic "slice bounds out of range")) ⦄ a.within hi ⦃ Q; E ⦄ := by
  simpa using GoM.triple_panics (Slice.within_spec a hi) (msg := "slice bounds out of range")
    (fun h => by simp only [Slice.within, ite_eq_right h]) Q E

theorem toErrIf_panics {α : Type} (ok : α → Prop) [DecidablePred ok] (conv : α → Option Err) (x : α)
    (Q : Option Err → Prop) (E : GoError → Prop) :
    ⦃ (ok x → Q (conv x)) ∧ (¬ ok x → E .pastLen) ⦄ toErrIf ok conv x ⦃ Q; E ⦄ := by
  refine Triple.intro fun ⟨hq, he⟩ => ?_
  by_cases h : ok x
  · simp only [toErrIf, h, ite_true]
    exact (by vcgen : ⦃ Q (conv x) ⦄ (pure (conv x) : GoM (Option Err)) ⦃ Q; E ⦄).le_wp (hq h)
  · simp only [toErrIf, h, ite_false]
    exact (by vcgen : ⦃ E .pastLen ⦄ (throw .pastLen : GoM (Option Err)) ⦃ Q; E ⦄).le_wp (he h)

theorem Slice.splice_panics (a : Slice α) (lo hi : GoInt) (b : Slice α) (Q : Slice α → Prop)
    (E : GoError → Prop) :
    ⦃ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size ∧ (b.size : Int) = hi.toInt - lo.toInt →
          ∀ r : Slice α, (r.size = a.size ∧
        ∀ k : Nat, r.at! k = if lo.toInt.toNat ≤ k ∧ k < hi.toInt.toNat
          then b.at! (k - lo.toInt.toNat) else a.at! k) → Q r) ∧
      (¬ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ a.size ∧ (b.size : Int) = hi.toInt - lo.toInt) →
        ¬ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ a.size < hi.toInt) → E (.panic "slice bounds out of range")) ∧
      (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ a.size < hi.toInt → E .pastLen) ⦄
    a.splice lo hi b ⦃ Q; E ⦄ := by
  refine Triple.intro fun ⟨hq, he, hl⟩ => ?_
  exact (Slice.triple_outOfRange (Slice.splice_spec a lo hi b)
    (fun h => by simp only [Slice.splice, ite_eq_right h]) Q E).le_wp ⟨hq, he, fun h _ => hl h⟩

end

theorem Slice.withFirst_panics {α : Type} (s : Slice α) (Q : Slice α → Prop) (E : GoError → Prop) :
    ⦃ (0 < s.size → Q s) ∧ (¬ 0 < s.size → E (.panic "index out of range")) ⦄
    s.withFirst ⦃ Q; E ⦄ := by
  have := GoM.triple_panics (Slice.withFirst_spec s) (msg := "index out of range")
    (fun h => by simp only [Slice.withFirst, ite_eq_right h]) Q E
  simpa using this

theorem GoString.get_panics (s : GoString) (i : GoInt) (Q : UInt8 → Prop) (E : GoError → Prop) :
    ⦃ (0 ≤ i.toInt ∧ i.toInt < s.size → Q (s.at! i.toInt.toNat)) ∧
      (¬ (0 ≤ i.toInt ∧ i.toInt < s.size) → E (.panic "index out of range")) ⦄ s.get i ⦃ Q; E ⦄ := by
  have := GoM.triple_panics (GoString.get_spec s i) (msg := "index out of range")
    (fun h => by simp only [GoString.get, ite_eq_right h]) Q E
  simpa using this

theorem GoString.slice_panics (s : GoString) (lo hi : GoInt) (Q : GoString → Prop)
    (E : GoError → Prop) :
    ⦃ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ s.size →
          ∀ r : GoString, ((r.size : Int) = hi.toInt - lo.toInt ∧
        ∀ k : Nat, k < r.size → r.at! k = s.at! (lo.toInt.toNat + k)) → Q r) ∧
      (¬ (0 ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ s.size) → E (.panic "slice bounds out of range")) ⦄
    s.slice lo hi ⦃ Q; E ⦄ :=
  GoM.triple_panics (GoString.slice_spec s lo hi) (msg := "slice bounds out of range")
    (fun h => by simp only [GoString.slice, ite_eq_right h]) Q E

theorem goDiv_panics {α : Type} [Div α] [OfNat α 0] [DecidableEq α] (x y : α) (Q : α → Prop)
    (E : GoError → Prop) :
    ⦃ (y ≠ 0 → Q (x / y)) ∧ (y = 0 → E (.panic "integer divide by zero")) ⦄ goDiv x y ⦃ Q; E ⦄ := by
  have := GoM.triple_panics (goDiv_spec x y) (msg := "integer divide by zero")
    (fun h => by simp only [goDiv, ite_eq_left (Classical.not_not.mp h)]) Q E
  simpa using this

theorem goMod_panics {α : Type} [Mod α] [OfNat α 0] [DecidableEq α] (x y : α) (Q : α → Prop)
    (E : GoError → Prop) :
    ⦃ (y ≠ 0 → Q (x % y)) ∧ (y = 0 → E (.panic "integer divide by zero")) ⦄ goMod x y ⦃ Q; E ⦄ := by
  have := GoM.triple_panics (goMod_spec x y) (msg := "integer divide by zero")
    (fun h => by simp only [goMod, ite_eq_left (Classical.not_not.mp h)]) Q E
  simpa using this

theorem goShiftCount_panics (n : Int) (Q : Nat → Prop) (E : GoError → Prop) :
    ⦃ (0 ≤ n → Q n.toNat) ∧ (n < 0 → E (.panic "negative shift amount")) ⦄
    goShiftCount n ⦃ Q; E ⦄ := by
  have := GoM.triple_panics (goShiftCount_spec n) (msg := "negative shift amount")
    (fun h => by simp only [goShiftCount, ite_eq_left (Classical.not_not.mp h)]) Q E
  simpa using this

theorem Ptr.get_panics {α : Type} (p : Option α) (Q : α → Prop) (E : GoError → Prop) :
    ⦃ (p ≠ none →
          ∀ r : α, (p = some r) → Q r) ∧
      (¬ (p ≠ none) → E (.panic "invalid memory address or nil pointer dereference")) ⦄
    Ptr.get p ⦃ Q; E ⦄ :=
  GoM.triple_panics (Ptr.get_spec p)
    (msg := "invalid memory address or nil pointer dereference")
    (fun h => by rw [Classical.not_not.mp h]; rfl) Q E

/-- A call of a function with `//lean:on_panic C`: the caller goes on with the
result, or with the panic and `C`. `go_spec` gives each such contract this form,
so that `vcgen` goes on at the panic, and does not stop at an unknown error. -/
theorem GoM.triple_onPanic {α : Type} {x : GoM α} {P C : Prop} {R : α → Prop}
    (h : ⦃ P ⦄ x ⦃ R; GoError.onPanic C ⦄) (Q : α → Prop) (E : GoError → Prop) :
    ⦃ P ∧ (∀ r, R r → Q r) ∧ (∀ msg, C → E (.panic msg)) ⦄ x ⦃ Q; E ⦄ := by
  apply Triple.intro
  intro ⟨hp, hq, he⟩
  have := Except.of_eq_wp (prog := x) rfl
    (fun r => match r with | .ok a => R a | .error e => GoError.onPanic C e) (h.le_wp hp)
  cases x with
  | ok a => exact (by vcgen : ⦃ Q a ⦄ (pure a : GoM α) ⦃ Q; E ⦄).le_wp (hq a this)
  | error e =>
    cases e with
    | panic s =>
      exact (by vcgen : ⦃ E (.panic s) ⦄ (throw (.panic s) : GoM α) ⦃ Q; E ⦄).le_wp (he s this)
    | exit c => exact this.elim
    | pastLen => exact this.elim
    | blocked => exact this.elim
    | otherKey => exact this.elim

/-- `GoM.triple_onPanic` for a function that reads an input. -/
theorem GoIO.triple_onPanic {α : Type} {x : GoIO α} {P C : Prop} {R : α → Prop}
    (h : ⦃ fun _ => P ⦄ x ⦃ fun r _ => R r; GoError.onPanic C ⦄) (Q : α → World → Prop)
    (E : GoError → Prop) :
    ⦃ fun _ => P ∧ (∀ r w, R r → Q r w) ∧ (∀ msg, C → E (.panic msg)) ⦄ x ⦃ Q; E ⦄ := by
  constructor
  intro w ⟨hp, hq, he⟩
  have h1 := h.le_wp w hp
  rw [StateT.wp_apply_eq] at h1 ⊢
  have := Except.of_eq_wp (prog := x.run w) rfl
    (fun r => match r with | .ok a => R a.1 | .error e => GoError.onPanic C e) h1
  cases hx : x.run w with
  | ok a =>
    rw [hx] at this
    exact (by vcgen : ⦃ Q a.1 a.2 ⦄ (pure a : GoM (α × World)) ⦃ fun p => Q p.1 p.2; E ⦄).le_wp
      (hq _ _ this)
  | error e =>
    rw [hx] at this
    cases e with
    | panic s =>
      exact (by vcgen : ⦃ E (.panic s) ⦄ (throw (.panic s) : GoM (α × World))
        ⦃ fun p => Q p.1 p.2; E ⦄).le_wp (he s this)
    | exit c => exact this.elim
    | pastLen => exact this.elim
    | blocked => exact this.elim
    | otherKey => exact this.elim

/-- `GoM.recovering` is right: with a proved triple of the body, a panic gives
`none`, and only a panic. -/
theorem GoM.recovering_eq_none {α : Type} (x : GoM α) :
    GoM.recovering x = .ok none ↔ ∃ msg, x = .error (.panic msg) := by
  cases x with
  | ok a => simp [GoM.recovering]
  | error e => cases e <;> simp [GoM.recovering]

/-- `x` returns a value for which `Q` is false, panics with `C` false, or
exits. A slice past its length decides nothing, and nor does a stop at the bound
of a loop or at a key of a `map[any]V`. -/
def GoM.refutesOnPanic {α : Type} (x : GoM α) (Q : α → Prop) (C : Prop) [DecidablePred Q]
    [Decidable C] : Bool :=
  match x with
  | .ok r => !decide (Q r)
  | .error (.panic _) => !decide C
  | .error (.exit _) => true
  | .error .pastLen | .error .blocked | .error .otherKey => false

/-- A contract with `//lean:on_panic C` is false if its precondition is true
and `GoM.refutesOnPanic` is (`go2lean refute`). -/
theorem GoM.not_triple_onPanic {α : Type} {x : GoM α} {P C : Prop} {Q : α → Prop}
    [DecidablePred Q] [Decidable C] (h : ⦃ P ⦄ x ⦃ Q; GoError.onPanic C ⦄) (hp : P)
    (hx : GoM.refutesOnPanic x Q C = true) : False := by
  have := Except.of_eq_wp (prog := x) rfl
    (fun r => match r with | .ok a => Q a | .error e => GoError.onPanic C e) (h.le_wp hp)
  cases x with
  | ok a => simp [GoM.refutesOnPanic, this] at hx
  | error e =>
    cases e with
    | panic s =>
      have hc : C := this
      simp [GoM.refutesOnPanic, hc] at hx
    | exit c => exact this.elim
    | pastLen => exact this.elim
    | blocked => exact this.elim
    | otherKey => exact this.elim

end Go2Lean

/-- `go_verify` for a function that can panic by its contract
(`//lean:on_panic`), or that recovers: an operation that panics, such as an
index that is out of range, is a path of its own, where the proof shows the
condition of `//lean:on_panic`, or the contract of the recovered return. -/
macro "go_verify_panic" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  vcgen [$defs,*, Go2Lean.Slice.get_panics, Go2Lean.Slice.set_panics, Go2Lean.Slice.swap_panics,
    Go2Lean.Slice.make_panics, Go2Lean.Slice.slice_panics, Go2Lean.Slice.extract_panics,
    Go2Lean.Slice.slice3_panics, Go2Lean.Slice.partIdx_panics, Go2Lean.Slice.splice_panics,
    Go2Lean.toErrIf_panics,
    Go2Lean.Slice.withFirst_panics, Go2Lean.Slice.within_panics,
    Go2Lean.GoString.get_panics, Go2Lean.GoString.slice_panics, Go2Lean.goDiv_panics,
    Go2Lean.goMod_panics, Go2Lean.goShiftCount_panics, Go2Lean.Ptr.get_panics]
  all_goals go_zeta
  all_goals (try go_nodeep go_fn_inst)
  go_vcs))
