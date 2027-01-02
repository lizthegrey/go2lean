/-
Proofs of the contracts of package errors, and the headline theorems of the corpus
entry (corpus/pkg-errors/README.md): `Cause_root`, `Cause_Wrap` and `Wrap_root`, at
the end of the file.

The loop of `Cause` needs a stronger invariant than a contract can have. So
`CauseLoop` is a copy of the model of `Cause` with that invariant, and
`CauseLoop_eq` says that the two are the same.
-/
import errors_gen

open Go2Lean Std.WP

namespace errors

theorem fundamental.Error.correct : fundamental.Error.spec := by
  intro f
  go_verify [fundamental.Error]
go_spec fundamental.Error.correct

theorem withStack.Unwrap.correct : withStack.Unwrap.spec := by
  intro w
  go_verify [withStack.Unwrap]
go_spec withStack.Unwrap.correct

theorem withMessage.Error.correct : withMessage.Error.spec := by
  intro w
  go_verify [withMessage.Error]
go_spec withMessage.Error.correct

theorem withMessage.Unwrap.correct : withMessage.Unwrap.spec := by
  intro w
  go_verify [withMessage.Unwrap]
go_spec withMessage.Unwrap.correct

theorem withStack.Error.correct : withStack.Error.spec := by
  intro x
  go_verify [withStack.Error]
go_spec withStack.Error.correct

theorem callers.correct : callers.spec := by
  go_verify [callers]
go_spec callers.correct

theorem New.correct : New.spec := by
  intro message
  vcgen [New]
  all_goals go_norm
  all_goals simp [fundamental.Error, Ptr.get, *]
go_spec New.correct

theorem Errorf.correct : Errorf.spec := by
  intro format args
  go_verify [Errorf]
go_spec Errorf.correct

theorem WithStack.correct : WithStack.spec := by
  intro err
  vcgen [WithStack]
  all_goals go_norm
  all_goals try go_vcs
  all_goals cases err <;> simp_all [withStack.Error, Err.error, Err.textOf]
go_spec WithStack.correct

theorem withStack.Cause.correct : withStack.Cause.spec := by
  intro w
  go_verify [withStack.Cause]
go_spec withStack.Cause.correct

theorem Wrap.correct : Wrap.spec := by
  intro err message
  go_verify [Wrap]
go_spec Wrap.correct

theorem Wrapf.correct : Wrapf.spec := by
  intro err format args
  go_verify [Wrapf]
go_spec Wrapf.correct

theorem WithMessage.correct : WithMessage.spec := by
  intro err message
  go_verify [WithMessage]
go_spec WithMessage.correct

theorem WithMessagef.correct : WithMessagef.spec := by
  intro err format args
  go_verify [WithMessagef]
go_spec WithMessagef.correct

theorem withMessage.Cause.correct : withMessage.Cause.spec := by
  intro w
  go_verify [withMessage.Cause]
go_spec withMessage.Cause.correct

theorem Cause.correct : Cause.spec := by
  intro err
  go_verify [Cause]
go_spec Cause.correct

theorem Unwrap.correct : Unwrap.spec := by
  intro err
  go_verify [Unwrap]
go_spec Unwrap.correct

theorem Frame.pc'.correct : Frame.pc'.spec := by
  intro f
  go_verify [Frame.pc']
go_spec Frame.pc'.correct

theorem Frame.file'.correct : Frame.file'.spec := by
  intro f
  go_verify [Frame.file']
go_spec Frame.file'.correct

theorem Frame.line'.correct : Frame.line'.spec := by
  intro f
  go_verify [Frame.line']
go_spec Frame.line'.correct

theorem Frame.name'.correct : Frame.name'.spec := by
  intro f
  go_verify [Frame.name']
go_spec Frame.name'.correct

/-- One after an index of a string does not wrap. -/
theorem index_succ {t sub : List UInt8} {r : Int} (h : Strings.IsFirstIndex t sub r)
    (hs : sub.length = 1) (ht : t.length < 2 ^ 63) :
    0 ≤ (r + 1).bmod (2 ^ 64) ∧ (r + 1).bmod (2 ^ 64) ≤ t.length := by
  have h1 := h.lower
  by_cases h0 : 0 ≤ r
  · have := (h.found h0).1
    rw [Int.bmod_eq_of_le] <;> omega
  · have : r = -1 := by omega
    subst this
    simp

theorem funcname.correct : funcname.spec := by
  intro name
  vcgen [funcname]
  all_goals go_norm
  all_goals try go_vcs
  all_goals
    rename_i h _ _ _ _ _ _ _
    have := index_succ (by assumption) rfl (by simpa using by assumption)
    simp only [Array.length_toList] at this
    omega
go_spec funcname.correct

/-- A `Sprintf` returns or panics. -/
theorem sprintf_any (format : GoString) (args : List FmtArg) :
    ⦃ True ⦄ Std.fmtSprintf format args ⦃ fun _ => True; fun _ => True ⦄ := by
  unfold Std.fmtSprintf
  split
  · split <;> vcgen
  · vcgen

theorem Frame.MarshalText.correct : Frame.MarshalText.spec := by
  intro f
  vcgen [Frame.MarshalText, -Std.fmtSprintf_spec, sprintf_any]
  all_goals go_norm
go_spec Frame.MarshalText.correct

/-! ## Cause, for the errors that the package makes

The contract of `Cause` in the Go file is about nil only, because an error can have a
`Cause` method that gives the error itself, and then `Cause` does not end. The theorems
here are about each error that the package makes of an error with no `Cause` method. -/

/-- The error has a `Cause` method: the `ok` of `_, ok := err.(causer)` in `Cause`. -/
def hasCause (e : Err) : Bool := ((errAs_causer (some e)).valueD (none, false)).2

theorem errAs_causer_eq (e : Err) :
    errAs_causer (some e) = pure (if hasCause e then (some e, true) else (none, false)) := by
  unfold hasCause errAs_causer
  generalize Err.has _ _ _ = f
  cases h : f e <;> simp [Err.assertIface, h]

/-- `Root err r`: `err` is `r` with calls of `WithStack` and `WithMessage` on it, as many
as you like, where `r` is nil or an error that has no `Cause` method. A `Wrap` is a
`WithMessage` and a `WithStack`. -/
inductive Root : Option Err → Option Err → Prop
  | nil : Root none none
  | base (e : Err) (h : hasCause e = false) : Root (some e) (some e)
  | message (x : withMessage) (r : Option Err) (h : Root x.cause r) : Root (toErrPtr x) r
  | stack (x : withStack) (r : Option Err) (h : Root x.error r) :
      Root (@toErrPtr withStack withStack.errTypePtr.dictionary x) r

theorem hasCause_message (x : withMessage) :
    ∃ e, toErrPtr x = some e ∧ hasCause e = true ∧ errAs_causer_Cause (some e) = pure x.cause := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [hasCause, errAs_causer, Err.assertIface, Err.has, Err.inTypes]
  · simp [errAs_causer_Cause, Err.asTypeOf, Err.asType, withMessage.Cause, Ptr.get]
    rfl

theorem hasCause_stack (x : withStack) :
    ∃ e, @toErrPtr withStack withStack.errTypePtr.dictionary x = some e ∧ hasCause e = true ∧
      errAs_causer_Cause (some e) = pure x.error := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [hasCause, errAs_causer, Err.assertIface, Err.has, Err.inTypes]
  · simp [errAs_causer_Cause, Err.asTypeOf, Err.asType, withStack.Cause, Ptr.get]
    rfl

/-- The result of `Cause` has no `Cause` method, or it is nil. -/
theorem Root.no_cause {err r : Option Err} (h : Root err r) :
    ∀ e, r = some e → hasCause e = false := by
  induction h with
  | nil => simp
  | base e h => simpa using h
  | message _ _ _ ih => exact ih
  | stack _ _ _ ih => exact ih

mutual
/-- The number of errors in an error, with the errors in its fields. -/
def size : Err → Nat
  | .val _ _ _ l _ _ => 1 + sizes l
  | _ => 1
/-- The sum of `size` over a list. -/
def sizes : List (Option Err) → Nat
  | [] => 0
  | some e :: l => size e + sizes l
  | none :: l => sizes l
end

/-- `Cause`, with the invariant and the measure of `Cause_root` on its loop. -/
def CauseLoop (root : Option Err) (err : (Option Go2Lean.Err)) : GoM (Option Go2Lean.Err) := do
  let mut err_1 := err
  while err_1.isSome
    invariant done =>
      Root err_1 root ∧ (done → err_1 = root)
    decreasing sizes [err_1]
  do
    let r ← errAs_causer err_1
    let cause : (Option Go2Lean.Err) := r.1
    let ok : Bool := r.2
    if !ok then
      break
    err_1 := (← errAs_causer_Cause cause)
  return err_1

/-- It is the model of `Cause`: an invariant and a measure do not change the loop. -/
theorem CauseLoop_eq (root err : Option Err) : CauseLoop root err = Cause err := rfl

/-- A step of the loop, for an error that has a `Cause` method. -/
theorem Root.step {e : Err} {r : Option Err} (h : Root (some e) r) :
    (hasCause e = false ∧ r = some e) ∨
    (hasCause e = true ∧ ∃ c, errAs_causer_Cause (some e) = pure c ∧ Root c r ∧ sizes [c] < sizes [some e]) := by
  generalize hs : some e = o at h
  cases h with
  | nil => simp at hs
  | base e' h => cases hs; exact .inl ⟨h, rfl⟩
  | message x r h =>
    obtain ⟨e', h1, h2, h3⟩ := hasCause_message x
    rw [h1] at hs ⊢; cases hs
    refine .inr ⟨h2, _, h3, h, ?_⟩
    cases h1
    simp [size, sizes, ErrType.errs]
  | stack x r h =>
    obtain ⟨e', h1, h2, h3⟩ := hasCause_stack x
    rw [h1] at hs ⊢; cases hs
    refine .inr ⟨h2, _, h3, h, ?_⟩
    cases h1
    simp [size, sizes, ErrType.errs]

theorem Root.of_nil {r : Option Err} (h : Root none r) : r = none := by
  generalize hs : none = o at h
  cases h with
  | nil => rfl
  | base e h => cases hs
  | message x r h => simp [toErrPtr] at hs
  | stack x r h => simp [toErrPtr] at hs

/-- A precondition as a hypothesis. -/
theorem of_pre {α : Type} {x : GoM α} {P : Prop} {Q : α → Prop} (h : P → ⦃ True ⦄ x ⦃ Q ⦄) :
    ⦃ P ⦄ x ⦃ Q ⦄ :=
  Triple.iff.mpr fun hp => (h hp).le_wp trivial

theorem errAs_causer_root (err r : Option Err) :
    ⦃ Root err r ∧ err ≠ none ⦄ errAs_causer err
    ⦃ fun x => x = (err, true) ∧ err.any hasCause ∨ x.2 = false ∧ err = r ⦄ := by
  refine of_pre fun ⟨h, hn⟩ => ?_
  cases err with
  | none => exact absurd rfl hn
  | some e =>
    rw [errAs_causer_eq]
    vcgen
    rcases h.step with ⟨h1, h2⟩ | ⟨h1, _⟩ <;> simp_all

theorem errAs_causer_Cause_root (r err : Option Err) :
    ⦃ Root err r ∧ err.any hasCause ⦄ errAs_causer_Cause err
    ⦃ fun c => Root c r ∧ sizes [c] < sizes [err] ⦄ := by
  refine of_pre fun ⟨h, hc⟩ => ?_
  cases err with
  | none => simp at hc
  | some e =>
    rcases h.step with ⟨h1, _⟩ | ⟨_, c, h1, h2⟩
    · simp_all
    · rw [h1]
      vcgen
      · exact h2.1
      · exact h2.2

/-- **`Cause` gives the first error.** For `r` with any number of calls of `WithStack`,
`WithMessage` and `Wrap` on it, `Cause` ends, does not panic, and gives `r`. -/
theorem Cause_root (err r : Option Err) (h : Root err r) :
    ⦃ True ⦄ Cause err ⦃ fun x => x = r ⦄ := by
  rw [← CauseLoop_eq r]
  vcgen [CauseLoop, -errAs_causer, -errAs_causer_Cause, errAs_causer_root _ r, errAs_causer_Cause_root r]
  all_goals go_norm
  all_goals try grind [Root.of_nil]

/-! ## The text of an error, and `Cause` after each function that makes one -/

theorem withMessage.Error_text (x : withMessage) :
    ⦃ withMessage.errType_ok x ⦄ withMessage.Error (some x)
    ⦃ fun t => t.data = x.msg.data ++ #[58, 32] ++ (Err.textOf x.cause).data ⦄ := by
  have hc : ∀ h, (GoString.ofList [58, 32] h).data = #[58, 32] := fun _ => rfl
  vcgen [withMessage.Error]
  all_goals go_norm
  all_goals try simp only [hc] at *
  all_goals try omega
  all_goals simp_all [Array.append_assoc]

/-- The text of a `withMessage`: the message, ": ", and the text of the cause. -/
theorem withMessage.text (x : withMessage) (h : withMessage.errType_ok x) :
    ((withMessage.Error (some x)).valueD default).data =
      x.msg.data ++ #[58, 32] ++ (Err.textOf x.cause).data := by
  obtain ⟨r, hr, hq⟩ := GoM.ok_of_triple (withMessage.Error_text x) h
  rw [hr]; exact hq

/-- The text of a `withStack`: the text of its error. -/
theorem withStack.text (x : withStack) (h : x.error ≠ none) :
    (withStack.Error x).valueD default = Err.textOf x.error := by
  obtain ⟨e, st⟩ := x
  cases e with
  | none => exact absurd rfl h
  | some e => simp [Err.textOf, withStack.Error, Err.error]

theorem textOf_toErrPtr {α : Type} [ErrType α] (x : α) :
    Err.textOf (toErrPtr x) = ErrType.error x := by
  simp [toErrPtr, Err.textOf, Err.text]

theorem withStack.textOf (x : withStack) (h : x.error ≠ none) :
    Err.textOf (@toErrPtr withStack withStack.errTypePtr.dictionary x) = Err.textOf x.error := by
  rw [@textOf_toErrPtr _ withStack.errTypePtr.dictionary]
  exact withStack.text x h

theorem text_ok {err : Option Err} {message : GoString} (h : err ≠ none)
    (hm : message.size ≤ 2 ^ 61) (ht : (Err.textOf err).size ≤ 2 ^ 62) :
    withMessage.errType_ok { cause := err, msg := message } := by
  simp only [withMessage.errType_ok, Option.getD_some]
  and_intros <;> first | exact h | simp; done | omega

/-- `WithMessage`: what `Cause` gives does not change, and the text is the message, ": ",
and the text of `err`. -/
theorem WithMessage_root (err : Option Err) (message : GoString) :
    ⦃ err = none ∨ message.size ≤ 2 ^ 61 ∧ (Err.textOf err).size ≤ 2 ^ 62 ⦄ WithMessage err message
    ⦃ fun e => (∀ r, Root err r → Root e r) ∧ (err ≠ none → e ≠ none ∧
      (Err.textOf e).data = message.data ++ #[58, 32] ++ (Err.textOf err).data) ⦄ := by
  refine of_pre fun hp => ?_
  by_cases hn : err = none
  · subst hn
    vcgen [WithMessage] <;> simp_all
  obtain ⟨hm, ht⟩ := hp.resolve_left hn
  have ok := text_ok hn hm ht
  vcgen [WithMessage]
  all_goals try simp only [go_simp] at ok ⊢
  all_goals
    first
      | (simp_all; done)
      | exact .message _ _ (by assumption)
      | exact Option.some_ne_none _
      | exact withMessage.text _ ok
      | (rw [textOf_toErrPtr]; exact withMessage.text _ ok)

/-- `WithStack`: what `Cause` gives does not change, and the text is the text of `err`. -/
theorem WithStack_root (err : Option Err) :
    ⦃ fun _ => True ⦄ WithStack err
    ⦃ fun e _ => (∀ r, Root err r → Root e r) ∧ (err ≠ none → e ≠ none) ∧
      Err.textOf e = Err.textOf err ⦄ := by
  vcgen [WithStack]
  all_goals go_norm
  all_goals
    first
      | assumption
      | exact .stack _ _ (by assumption)
      | exact withStack.text _ (by assumption)
      | simp_all [toErrPtr]

/-- `Wrap`: what `Cause` gives does not change, and the text is the message, ": ", and the
text of `err`. -/
theorem Wrap_root (err : Option Err) (message : GoString) :
    ⦃ fun _ => err = none ∨ message.size ≤ 2 ^ 61 ∧ (Err.textOf err).size ≤ 2 ^ 62 ⦄
    Wrap err message
    ⦃ fun e _ => (∀ r, Root err r → Root e r) ∧ (err ≠ none → e ≠ none ∧
      (Err.textOf e).data = message.data ++ #[58, 32] ++ (Err.textOf err).data) ⦄ := by
  by_cases hn : err = none
  · subst hn
    vcgen [Wrap]
    all_goals go_norm
    all_goals simp_all
  vcgen [Wrap]
  all_goals
    have ok := text_ok (message := message) hn (by simp_all) (by simp_all)
    have hs := ok
    simp only [withMessage.errType_ok, Option.getD_some, GoString.size] at hs
    go_norm
  all_goals
    first
      | (simp_all; done)
      | omega
      | exact .stack _ _ (.message _ _ (by assumption))
      | exact hs.1.2
      | exact hs.2
      | exact hs.1.1.2
      | exact hs.1.2.2
      | exact Option.some_ne_none _
      | (rw [withStack.text _ (Option.some_ne_none _), textOf_toErrPtr]
         exact withMessage.text _ ok)

/-- `New` gives an error with the message as its text, and `Cause` of it is the error. -/
theorem New_root (message : GoString) :
    ⦃ fun _ => True ⦄ New message ⦃ fun e _ => e ≠ none ∧ Root e e ∧ Err.textOf e = message ⦄ := by
  vcgen [New]
  all_goals go_norm
  · exact .base _ (by simp [hasCause, errAs_causer, Err.assertIface, Err.has, Err.inTypes])
  · simp [fundamental.Error, Ptr.get]

theorem Root.unique {err r r' : Option Err} (h : Root err r) (h' : Root err r') : r = r' := by
  obtain ⟨x, hx, rfl⟩ := GoM.ok_of_triple (Cause_root err r h) trivial
  obtain ⟨y, hy, rfl⟩ := GoM.ok_of_triple (Cause_root err r' h') trivial
  rw [hx] at hy
  cases hy
  rfl

/-- `Cause_root` for an error that is `Root` of some error. -/
theorem Cause_any (err : Option Err) :
    ⦃ ∃ r, Root err r ⦄ Cause err ⦃ fun x => Root err x ⦄ := by
  refine of_pre fun ⟨r, h⟩ => ?_
  vcgen [Cause_root _ r, -Cause.correct]
  all_goals simp_all

/-- **`errors.Cause(errors.Wrap(err, message))` is `errors.Cause(err)`.** -/
theorem Cause_Wrap (err r : Option Err) (message : GoString) (h : Root err r) :
    ⦃ fun _ => err = none ∨ message.size ≤ 2 ^ 61 ∧ (Err.textOf err).size ≤ 2 ^ 62 ⦄
    (do let e ← Wrap err message; Cause e : GoIO (Option Err))
    ⦃ fun x _ => x = r ⦄ := by
  vcgen [Wrap_root, Cause_any, -Wrap.correct, -Cause.correct]
  · exact ⟨r, ‹(∀ r, Root err r → Root _ r) ∧ _›.1 r h⟩
  · exact ‹Root _ _›.unique (‹(∀ r, Root err r → Root _ r) ∧ _›.1 r h)

/-- The theorems together, on a program: the error of `New` with `WithMessage`, `Wrap`
and `WithStack` on it has the text "c: b: a", and `Cause` gives the error
of `New`. -/
theorem Cause_chain :
    ⦃ fun _ => True ⦄
    (do let e ← New (GoString.ofList [97])
        let m ← WithMessage e (GoString.ofList [98])
        let w ← Wrap m (GoString.ofList [99])
        let s ← WithStack w
        return (e, Err.textOf s, ← Cause s) : GoIO (Option Err × GoString × Option Err))
    ⦃ fun x _ => x.1 ≠ none ∧ x.2.2 = x.1 ∧ x.2.1.data = #[99, 58, 32, 98, 58, 32, 97] ⦄ := by
  vcgen [New_root, WithMessage_root, Wrap_root, WithStack_root, Cause_any, -New.correct,
    -WithMessage.correct, -Wrap.correct, -WithStack.correct, -Cause.correct]
  · exact .inr (by simp_all)
  · exact .inr (by simp_all)
  all_goals first | grind [Root.unique] | simp_all

end errors
