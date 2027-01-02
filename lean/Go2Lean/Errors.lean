/-
Models of the `errors` package: `errors.Is`, `errors.As`, `errors.Unwrap` and
`errors.Join`, and the error types of a package (`ErrType`).

| Go | Model |
|---|---|
| `errors.New(msg)` in a function | `errorsNew` |
| `var ErrX = errors.New(msg)` | `errorsSentinel` |
| `fmt.Errorf` with no, one, or more `%w` | `errorf`, `errorfW`, `errorfWs` |
| `errors.Is(err, target)` | `Std.errorsIs` (`errorsIs`) |
| `errors.As(err, &target)` | `Std.errorsAs` (`errorsAs`) |
| `errors.Unwrap(err)` | `Std.errorsUnwrap` (`errorsUnwrap`) |
| `errors.Join(errs...)` | `Std.errorsJoin` (`errorsJoin`) |
| `err == ErrX` for a sentinel `ErrX` | `Err.isSentinel` |
| `errors.Is(err, x)` for a value `x` of a string error type | `Err.hasStr` |
| `err == x` for a value `x` of a string error type | `Err.isStr` |
| a value `x` of an error type `T` of a package, as an `error` | `toErr x` |

Identity. In Go, `errors.New` gives a new pointer, and `errors.Is` compares
pointers. The model has no pointers. It gives an identity only to a sentinel:
`var ErrX = errors.New(msg)` at the package level, which no function
changes. Its identity is its Go import path and its name, such as
`"github.com/kitproj/go2lean/examples/errs.ErrX"`, as for the standard
library (`"io.EOF"`), so each use of `ErrX` has it and no other error has
it (issue #776: the Lean namespace follows the directory, so it is not
used). An `errors.New` in a function makes an error with no identity
(`.new none msg`): each call makes a new pointer, which no later
`errors.Is` target can be, because the translator permits only sentinels, nil
and values of string error types as targets. So `errorsIs` is exact on each target that the translator
permits.

The walk. `errors.Is` and `errors.As` visit the error and then the errors
that it wraps, depth first, in the order of `Unwrap()` (`Err.chain`).
-/
import Go2Lean.Strings
import Go2Lean.Ptr

open Std.WP

namespace Go2Lean

/-- An error type of a package has an `Error() string` method. Its payload
is a named string or a struct with integer, boolean, string and `error`
fields. It can have an `Unwrap() error` method. The translator supplies the
dictionary for the Go type. `ofFields_fields` is what
`errors.As` needs: the fields give back the value.

`error` is the text of the `Error()` method, and `unwrap` the result of the
`Unwrap()` method. The translator reads the Lean models of the methods with
`GoM.valueD`, which gives a default value on a panic. They do not panic: the
proof of each method shows it for every value (the translator rejects
`//lean:may_panic` on them, and any `//lean:requires` other than that a
pointer receiver is not nil, issue #657). -/
class ErrType (α : Type) where
  /-- The Go import path and the name of the type (`"strconv.NumError"`):
  no other type has it (issue #776). -/
  name : String
  fields : α → List ErrField
  errs : α → List (Option Err)
  ofFields : List ErrField → List (Option Err) → Option α
  ofFields_fields : ∀ x, ofFields (fields x) (errs x) = some x
  /-- The text of the `Error()` method. -/
  error : α → GoString
  /-- The `Unwrap()` method, or nil if the type has none. -/
  unwrap : α → Option Err

/-- The value that `x` returns, or `d` if it panics. The `Error` and
`Unwrap` methods of an error type do not panic (their proofs show it), so
`ErrType` reads them with it. -/
def GoM.valueD {α : Type} (x : GoM α) (d : α) : α :=
  match x with
  | .ok a => a
  | .error _ => d

@[simp, go_simp] theorem GoM.valueD_pure {α : Type} (a d : α) : GoM.valueD (pure a) d = a := rfl

@[simp, go_simp] theorem GoM.valueD_throw {α : Type} (e : GoError) (d : α) :
    GoM.valueD (throw e) d = d := rfl

/-- The variables of the package `pkg` that its init functions write, if the
model of an init function fails. If Go fails there too, no function of the
package runs. But the model can also fail where Go does not (a slice expression
up to the capacity, `time.Unix` out of its range), so the value is unknown. -/
opaque GoM.initFailed {α : Type} [Inhabited α] (pkg : String) : α :=
  placeholder pkg fun _ => default

/-- A value of an error type, as an `error`. -/
def toErr {α : Type} [ErrType α] (x : α) : Option Err :=
  some (.val (ErrType.name α) false (ErrType.fields x) (ErrType.errs x) (ErrType.error x) (ErrType.unwrap x))

/-- A pointer `&T{…}` to a value of an error type, as an `error`. A pointer
is a new value with one owner in the model, so `Err.val` keeps the value, and
a flag that tells it from a value of the type. -/
def toErrPtr {α : Type} [ErrType α] (x : α) : Option Err :=
  some (.val (ErrType.name α) true (ErrType.fields x) (ErrType.errs x) (ErrType.error x) (ErrType.unwrap x))

/-- `conv x` (`toErr` or `toErrPtr`) for an error type with a `//lean:requires` on
its `Error` or `Unwrap` method, `ok`. The model has the text of the error from
here on, also where the method would panic, so it stops for a value for which
`ok` is false. Go does not panic there: `GoError.pastLen` is not a panic, no
contract permits it, and nothing recovers it (issue #1630). -/
def toErrIf {α : Type} (ok : α → Prop) [DecidablePred ok] (conv : α → Option Err) (x : α) :
    GoM (Option Err) :=
  if ok x then pure (conv x) else throw .pastLen

@[spec] theorem toErrIf_spec {α : Type} (ok : α → Prop) [DecidablePred ok] (conv : α → Option Err) (x : α) :
    ⦃ ok x ⦄ toErrIf ok conv x ⦃ fun r => r = conv x ⦄ := by
  vcgen [toErrIf]
  contradiction

@[simp, go_simp] theorem toErrPtr_ne_none {α : Type} [ErrType α] (x : α) : (toErrPtr x = none) ↔ False := by
  simp [toErrPtr]

@[simp, go_simp] theorem toErrPtr_isSome {α : Type} [ErrType α] (x : α) : (toErrPtr x).isSome = true := rfl

@[simp, go_simp] theorem Err.textOf_toErrPtr {α : Type} [ErrType α] (x : α) :
    Err.textOf (toErrPtr x) = ErrType.error x := by
  simp [Err.textOf, toErrPtr, Err.text]

@[simp, go_simp] theorem toErr_ne_none {α : Type} [ErrType α] (x : α) : (toErr x = none) ↔ False := by
  simp [toErr]

@[simp, go_simp] theorem toErr_isSome {α : Type} [ErrType α] (x : α) : (toErr x).isSome = true := rfl

@[simp, go_simp] theorem Err.textOf_toErr {α : Type} [ErrType α] (x : α) :
    Err.textOf (toErr x) = ErrType.error x := by
  simp [Err.textOf, toErr, Err.text]

/-! ## errors.Is -/

/-- The error, or an error that it wraps, is the sentinel `sid`. -/
def Err.hasId (e : Option Err) (sid : String) : Bool :=
  e.any (fun x => x.chain.any (fun n => n.sentinel == some sid))

/-- Go `errors.Is(err, target)`, for a target that is nil or a sentinel
(the translator permits no other target). For another target the model
gives false. -/
def errorsIs (e target : Option Err) : Bool :=
  match target with
  | none => e.isNone
  | some t => match t.sentinel with
    | some sid => Err.hasId e sid
    | none => false

theorem any_flatten_chain (l : List Err) (p : Err → Bool) :
    (l.map Err.chain).flatten.any p = l.any (fun x => x.chain.any p) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatten_cons, List.any_append, ih]

theorem any_filterMap_some {β : Type} (l : List (Option β)) (f : β → Bool) :
    (l.filterMap id).any f = l.any (Option.any f) := by
  induction l with
  | nil => rfl
  | cons o os ih => cases o <;> simp [ih]

@[simp, go_simp] theorem errorsIs_sentinel (e : Option Err) (sid : String) (msg : GoString) :
    errorsIs e (errorsSentinel sid msg) = Err.hasId e sid := rfl

@[simp, go_simp] theorem errorsIs_nil (e : Option Err) : errorsIs e none = e.isNone := rfl

@[simp, go_simp] theorem Err.hasId_none (sid : String) : Err.hasId none sid = false := rfl

@[simp, go_simp] theorem Err.hasId_sentinel (sid' sid : String) (msg : GoString) :
    Err.hasId (errorsSentinel sid' msg) sid = (sid' == sid) := by
  simp [Err.hasId, errorsSentinel, Err.chain, Err.sentinel]

@[simp, go_simp] theorem Err.hasId_errorsNew (msg : GoString) (sid : String) :
    Err.hasId (errorsNew msg) sid = false := by
  simp [Err.hasId, errorsNew, Err.chain, Err.sentinel]

@[simp, go_simp] theorem Err.hasId_errorf (format : GoString) (args : List FmtArg) (sid : String) :
    Err.hasId (errorf format args) sid = false := by
  simp [Err.hasId, errorf, Err.chain, Err.sentinel]

@[simp, go_simp] theorem Err.hasId_errorfW (format : GoString) (args : List FmtArg) (w : Option Err) (sid : String) :
    Err.hasId (errorfW format args w) sid = Err.hasId w sid := by
  cases w <;> simp [Err.hasId, errorfW, Err.chain, Err.sentinel]

@[simp, go_simp] theorem Err.hasId_errorfWs (format : GoString) (args : List FmtArg) (ws : List (Option Err))
    (sid : String) : Err.hasId (errorfWs format args ws) sid = ws.any (fun w => Err.hasId w sid) := by
  simp only [Err.hasId, errorfWs, Err.chain, Err.sentinel, Option.any_some, List.any_cons,
    any_flatten_chain, any_filterMap_some]
  simp

@[simp, go_simp] theorem Err.hasId_toErr {α : Type} [ErrType α] (x : α) (sid : String) :
    Err.hasId (toErr x) sid = Err.hasId (ErrType.unwrap x) sid := by
  cases h : ErrType.unwrap x <;> simp [Err.hasId, toErr, Err.chain, Err.sentinel, h]

@[simp, go_simp] theorem Err.hasId_toErrPtr {α : Type} [ErrType α] (x : α) (sid : String) :
    Err.hasId (toErrPtr x) sid = Err.hasId (ErrType.unwrap x) sid := by
  cases h : ErrType.unwrap x <;> simp [Err.hasId, toErrPtr, Err.chain, Err.sentinel, h]

/-! ## A comparison with a sentinel -/

/-- Go `err == ErrX`, where `ErrX` is the sentinel `sid`: the error is that
sentinel, not an error that wraps it. -/
def Err.isSentinel (e : Option Err) (sid : String) : Bool :=
  match e with
  | some (.new (some s) _) => s == sid
  | _ => false

@[simp, go_simp] theorem Err.isSentinel_none (sid : String) : Err.isSentinel none sid = false := rfl

@[simp, go_simp] theorem Err.isSentinel_sentinel (sid' sid : String) (msg : GoString) :
    Err.isSentinel (errorsSentinel sid' msg) sid = (sid' == sid) := rfl

@[simp, go_simp] theorem Err.isSentinel_errorsNew (msg : GoString) (sid : String) :
    Err.isSentinel (errorsNew msg) sid = false := rfl

@[simp, go_simp] theorem Err.isSentinel_errorf (format : GoString) (args : List FmtArg) (sid : String) :
    Err.isSentinel (errorf format args) sid = false := rfl

@[simp, go_simp] theorem Err.isSentinel_errorfW (format : GoString) (args : List FmtArg) (w : Option Err)
    (sid : String) : Err.isSentinel (errorfW format args w) sid = false := rfl

@[simp, go_simp] theorem Err.isSentinel_errorfWs (format : GoString) (args : List FmtArg)
    (ws : List (Option Err)) (sid : String) : Err.isSentinel (errorfWs format args ws) sid = false := rfl

@[simp, go_simp] theorem Err.isSentinel_toErr {α : Type} [ErrType α] (x : α) (sid : String) :
    Err.isSentinel (toErr x) sid = false := rfl

@[simp, go_simp] theorem Err.isSentinel_toErrPtr {α : Type} [ErrType α] (x : α) (sid : String) :
    Err.isSentinel (toErrPtr x) sid = false := rfl

/-- Equality to a sentinel determines the outer error. The message is
irrelevant to the identity test. This direction needs equality in Go:
`errors.Is` alone may match multiple sentinels in a joined error. -/
theorem Err.isSentinel_iff (e : Option Err) (sid : String) :
    Err.isSentinel e sid = true ↔ ∃ msg, e = errorsSentinel sid msg := by
  constructor
  · intro h
    match e, h with
    | some (.new (some s) msg), h =>
      simp only [Err.isSentinel, beq_iff_eq] at h
      subst h
      exact ⟨msg, rfl⟩
  · rintro ⟨msg, rfl⟩
    simp

/-- A sentinel matches exactly its own identity, even when another
sentinel has the same text. -/
theorem Err.hasId_of_sentinel_eq {e : Option Err} {sid : String}
    (h : Err.isSentinel e sid = true) (target : String) :
    Err.hasId e target = (sid == target) := by
  obtain ⟨msg, rfl⟩ := (Err.isSentinel_iff e sid).mp h
  simp

/-- An error that is the sentinel is also one for `errors.Is`. -/
theorem Err.hasId_of_isSentinel (e : Option Err) (sid : String) (h : Err.isSentinel e sid = true) :
    Err.hasId e sid = true := by
  simp [Err.hasId_of_sentinel_eq h]

/-- A single %w preserves the match with the wrapped sentinel. -/
theorem errorsIs_errorfW_of_isSentinel {e : Option Err} {sid : String}
    (h : Err.isSentinel e sid = true) (format : GoString) (args : List FmtArg) (msg : GoString) :
    errorsIs (errorfW format args e) (errorsSentinel sid msg) = true := by
  simp [Err.hasId_of_sentinel_eq h]

/-! ## Values of a string error type

Go compares two interface values by their dynamic types and their values. For
an error type that is a named string (`type Error string`), that is the name of
the type and the text, so the model needs no identity. The translator permits
no error type with an `Is` method. -/

/-- The fields of a string error type (`ErrType.fields`, `ErrType.errs`) are
the string `s`. -/
def ErrField.isText (fields : List ErrField) (errs : List (Option Err)) (s : GoString) : Bool :=
  match fields, errs with
  | [.str x], [] => decide (x = s)
  | _, _ => false

/-- The error is the value `s` of the string error type `ty`, not a pointer to
one, nor an error that wraps it. -/
def Err.isStrVal (e : Err) (ty : String) (s : GoString) : Bool :=
  match e with
  | .val t p fs es _ _ => t == ty && !p && ErrField.isText fs es s
  | _ => false

/-- Go `err == x`, for the value `x = s` of the string error type `ty`. -/
def Err.isStr (e : Option Err) (ty : String) (s : GoString) : Bool :=
  e.any (·.isStrVal ty s)

/-- Go `errors.Is(err, x)`, for the value `x = s` of the string error type
`ty`: the error, or an error that it wraps, is `x`. -/
def Err.hasStr (e : Option Err) (ty : String) (s : GoString) : Bool :=
  e.any (fun x => x.chain.any (·.isStrVal ty s))

section
variable (ty : String) (s : GoString)

@[simp, go_simp] theorem Err.isStr_none : Err.isStr none ty s = false := rfl

@[simp, go_simp] theorem Err.isStr_sentinel (sid : String) (msg : GoString) :
    Err.isStr (errorsSentinel sid msg) ty s = false := rfl

@[simp, go_simp] theorem Err.isStr_errorsNew (msg : GoString) :
    Err.isStr (errorsNew msg) ty s = false := rfl

@[simp, go_simp] theorem Err.isStr_errorf (format : GoString) (args : List FmtArg) :
    Err.isStr (errorf format args) ty s = false := rfl

@[simp, go_simp] theorem Err.isStr_errorfW (format : GoString) (args : List FmtArg) (w : Option Err) :
    Err.isStr (errorfW format args w) ty s = false := rfl

@[simp, go_simp] theorem Err.isStr_errorfWs (format : GoString) (args : List FmtArg)
    (ws : List (Option Err)) : Err.isStr (errorfWs format args ws) ty s = false := rfl

@[simp, go_simp] theorem Err.isStr_toErr {α : Type} [ErrType α] (x : α) :
    Err.isStr (toErr x) ty s =
      (ErrType.name α == ty && ErrField.isText (ErrType.fields x) (ErrType.errs x) s) := by
  simp [Err.isStr, toErr, Err.isStrVal]

@[simp, go_simp] theorem Err.isStr_toErrPtr {α : Type} [ErrType α] (x : α) :
    Err.isStr (toErrPtr x) ty s = false := by
  simp [Err.isStr, toErrPtr, Err.isStrVal]

@[simp, go_simp] theorem Err.hasStr_none : Err.hasStr none ty s = false := rfl

@[simp, go_simp] theorem Err.hasStr_sentinel (sid : String) (msg : GoString) :
    Err.hasStr (errorsSentinel sid msg) ty s = false := by
  simp [Err.hasStr, errorsSentinel, Err.chain, Err.isStrVal]

@[simp, go_simp] theorem Err.hasStr_errorsNew (msg : GoString) :
    Err.hasStr (errorsNew msg) ty s = false := by
  simp [Err.hasStr, errorsNew, Err.chain, Err.isStrVal]

@[simp, go_simp] theorem Err.hasStr_errorf (format : GoString) (args : List FmtArg) :
    Err.hasStr (errorf format args) ty s = false := by
  simp [Err.hasStr, errorf, Err.chain, Err.isStrVal]

@[simp, go_simp] theorem Err.hasStr_errorfW (format : GoString) (args : List FmtArg) (w : Option Err) :
    Err.hasStr (errorfW format args w) ty s = Err.hasStr w ty s := by
  cases w <;> simp [Err.hasStr, errorfW, Err.chain, Err.isStrVal]

@[simp, go_simp] theorem Err.hasStr_errorfWs (format : GoString) (args : List FmtArg)
    (ws : List (Option Err)) :
    Err.hasStr (errorfWs format args ws) ty s = ws.any (fun w => Err.hasStr w ty s) := by
  simp only [Err.hasStr, errorfWs, Err.chain, Err.isStrVal, Option.any_some, List.any_cons,
    any_flatten_chain, any_filterMap_some]
  simp

@[simp, go_simp] theorem Err.hasStr_toErr {α : Type} [ErrType α] (x : α) :
    Err.hasStr (toErr x) ty s =
      (ErrType.name α == ty && ErrField.isText (ErrType.fields x) (ErrType.errs x) s ||
        Err.hasStr (ErrType.unwrap x) ty s) := by
  cases h : ErrType.unwrap x <;> simp [Err.hasStr, toErr, Err.chain, Err.isStrVal, h]

@[simp, go_simp] theorem Err.hasStr_toErrPtr {α : Type} [ErrType α] (x : α) :
    Err.hasStr (toErrPtr x) ty s = Err.hasStr (ErrType.unwrap x) ty s := by
  cases h : ErrType.unwrap x <;> simp [Err.hasStr, toErrPtr, Err.chain, Err.isStrVal, h]

/-- An error that is the value is also one for `errors.Is`. -/
theorem Err.hasStr_of_isStr {e : Option Err} (h : Err.isStr e ty s = true) :
    Err.hasStr e ty s = true := by
  match e, h with
  | some (.val t p fs es m u), h =>
    simp only [Err.isStr, Option.any_some] at h
    cases u <;> simp [Err.hasStr, Err.chain, h]

end

/-! ## errors.As -/

/-- The value of type `α` (`ptr` false), or the pointer `*α` (`ptr` true),
that an error is, if it is one. -/
def Err.asType (α : Type) [ErrType α] (p : Bool) : Err → Option α
  | .val ty q fs es _ _ => if ty = ErrType.name α ∧ q = p then ErrType.ofFields fs es else none
  | _ => none

/-- A type assertion `err.(T)` on a value of type `T` that was made an `error`
(`toErr`) finds the value. -/
@[simp, go_simp] theorem Err.asType_toErr {α : Type} [ErrType α] (x : α) :
    Err.asType α false (.val (ErrType.name α) false (ErrType.fields x) (ErrType.errs x)
      (ErrType.error x) (ErrType.unwrap x)) = some x := by
  simp [Err.asType, ErrType.ofFields_fields]

/-- The same for a pointer `*T` that was made an `error` (`toErrPtr`). -/
@[simp, go_simp] theorem Err.asType_toErrPtr {α : Type} [ErrType α] (x : α) :
    Err.asType α true (.val (ErrType.name α) true (ErrType.fields x) (ErrType.errs x)
      (ErrType.error x) (ErrType.unwrap x)) = some x := by
  simp [Err.asType, ErrType.ofFields_fields]

/-- `x.(I)` for an error `e` of a type that the package does not know: a
package that imports it, or an opaque writer, can give one (issue #1071). The
model does not know if the type implements `I`, whose methods are the text
`iface`. The compiled stand-in says that it does not. -/
opaque Err.dynImplements : String → Err → Bool :=
  fun iface e => placeholderOn "dynImplements" (iface, e) fun _ => false

/-- The model knows that the dynamic type of the error does not implement the
interface: the types of `errors.New`, `fmt.Errorf` and `errors.Join`, and the
types in `no` (the name, and if it is a pointer). -/
@[simp, go_simp] def Err.notIn (no : List (String × Bool)) : Err → Bool
  | .val ty p _ _ _ _ => no.contains (ty, p)
  | _ => true

/-- An error in an `any` implements an interface that the model has no type for. -/
@[simp, go_simp] def Err.implements (no : List (String × Bool)) (iface : String) (e : Err) : Bool :=
  if e.notIn no then false else Err.dynImplements iface e

/-- The type `ty` (a pointer to it, if `p`) is in the list. -/
def Err.inTypes : List (String × Bool) → String → Bool → Bool
  | [], _, _ => false
  | (n, q) :: l, ty, p => decide (n = ty ∧ q = p) || Err.inTypes l ty p

@[simp, go_simp] theorem Err.inTypes_nil (ty : String) (p : Bool) : Err.inTypes [] ty p = false := rfl

@[simp, go_simp] theorem Err.inTypes_cons (n : String) (q : Bool) (l : List (String × Bool)) (ty : String) (p : Bool) :
    Err.inTypes ((n, q) :: l) ty p = (decide (n = ty ∧ q = p) || Err.inTypes l ty p) := rfl

/-- The dynamic type of the error implements the interface whose methods are the
text `iface`: the error types `yes` of the package do (the name, and if it is a
pointer), and the types `no`, and those of `errors.New`, `fmt.Errorf` and
`errors.Join`, do not. For another type the model does not know it. -/
def Err.has (yes no : List (String × Bool)) (iface : String) : Err → Bool
  | .val ty p fs es m u => Err.inTypes yes ty p ||
      (!Err.inTypes no ty p && Err.dynImplements iface (.val ty p fs es m u))
  | _ => false

/-- `c, ok := err.(I)` for an interface `I` that an error type of the package
implements, where `has` tells if the type of an error does: the error itself and
true, or nil and false. -/
def Err.assertIface (has : Err → Bool) : Option Err → Option Err × Bool
  | some e => if has e then (some e, true) else (none, false)
  | none => (none, false)

/-- The value of type `α`, or the pointer `*α`, that an `error` is, if it is one:
`Err.asType` of an error that can be nil. -/
def Err.asTypeOf (α : Type) [ErrType α] (p : Bool) (err : Option Err) : Option α :=
  err.bind (Err.asType α p)

@[simp, go_simp] theorem Err.assertIface_snd (has : Err → Bool) (err : Option Err) :
    (Err.assertIface has err).2 = err.any has := by
  cases err with
  | none => rfl
  | some e => by_cases h : has e = true <;> simp [Err.assertIface, h]

@[simp, go_simp] theorem Err.assertIface_eq_none (has : Err → Bool) (err : Option Err) :
    (Err.assertIface has err).1 = none ↔ err.any has = false := by
  cases err with
  | none => simp [Err.assertIface]
  | some x => by_cases h : has x = true <;> simp [Err.assertIface, h]

@[simp, go_simp] theorem Err.assertIface_isNone (has : Err → Bool) (err : Option Err) :
    (Err.assertIface has err).1.isNone = !err.any has := by
  cases err with
  | none => rfl
  | some e => by_cases h : has e = true <;> simp [Err.assertIface, h]

@[simp, go_simp] theorem Err.assertIface_some (has : Err → Bool) (err : Option Err) (e : Err) :
    (Err.assertIface has err).1 = some e ↔ err = some e ∧ has e = true := by
  cases err with
  | none => simp [Err.assertIface]
  | some x =>
    by_cases h : has x = true <;> simp [Err.assertIface, h]
    · rintro rfl; exact h
    · rintro rfl; simpa using h

@[simp, go_simp] theorem Err.asTypeOf_assertIface {α : Type} [ErrType α] (p : Bool) (has : Err → Bool)
    (err : Option Err) : Err.asTypeOf α p (Err.assertIface has err).1 =
      if err.any has then Err.asTypeOf α p err else none := by
  cases err with
  | none => rfl
  | some e => by_cases h : has e = true <;> simp [Err.assertIface, Err.asTypeOf, h]

@[simp, go_simp] theorem Err.asTypeOf_none {α : Type} [ErrType α] (p : Bool) :
    Err.asTypeOf α p none = none := rfl

@[simp, go_simp] theorem Err.asTypeOf_some {α : Type} [ErrType α] (p : Bool) (e : Err) :
    Err.asTypeOf α p (some e) = Err.asType α p e := rfl

/-- The fields of a value give it back (`ErrType.ofFields_fields`). -/
@[go_simp] theorem ErrType.ofFields_self {α : Type} [ErrType α] (x : α) :
    (ErrType.ofFields (ErrType.fields x) (ErrType.errs x) : Option α) = some x :=
  ErrType.ofFields_fields x

/-- The type of a value that was made an `error` (`toErr`) is known. -/
@[simp, go_simp] theorem Err.asTypeOf_toErr {α β : Type} [ErrType α] [ErrType β] (p : Bool) (x : β) :
    Err.asTypeOf α p (toErr x) = if ErrType.name β = ErrType.name α ∧ p = false then
      ErrType.ofFields (ErrType.fields x) (ErrType.errs x) else none := by
  cases p <;> simp [Err.asTypeOf, toErr, Err.asType]

@[simp, go_simp] theorem Err.asTypeOf_toErrPtr {α β : Type} [ErrType α] [ErrType β] (p : Bool) (x : β) :
    Err.asTypeOf α p (toErrPtr x) = if ErrType.name β = ErrType.name α ∧ p = true then
      ErrType.ofFields (ErrType.fields x) (ErrType.errs x) else none := by
  cases p <;> simp [Err.asTypeOf, toErrPtr, Err.asType]

@[simp, go_simp] theorem Err.any_has_toErr {α : Type} [ErrType α] (x : α)
    (yes no : List (String × Bool)) (iface : String) :
    (toErr x).any (Err.has yes no iface) = (Err.inTypes yes (ErrType.name α) false ||
      (!Err.inTypes no (ErrType.name α) false && Err.dynImplements iface (.val (ErrType.name α) false
        (ErrType.fields x) (ErrType.errs x) (ErrType.error x) (ErrType.unwrap x)))) := rfl

@[simp, go_simp] theorem Err.any_has_toErrPtr {α : Type} [ErrType α] (x : α)
    (yes no : List (String × Bool)) (iface : String) :
    (toErrPtr x).any (Err.has yes no iface) = (Err.inTypes yes (ErrType.name α) true ||
      (!Err.inTypes no (ErrType.name α) true && Err.dynImplements iface (.val (ErrType.name α) true
        (ErrType.fields x) (ErrType.errs x) (ErrType.error x) (ErrType.unwrap x)))) := rfl

@[simp, go_simp] theorem Err.any_has_none (has : Err → Bool) : (none : Option Err).any has = false := rfl

@[simp, go_simp] theorem Err.any_has_errorsNew (msg : GoString) (yes no : List (String × Bool)) (iface : String) :
    (errorsNew msg).any (Err.has yes no iface) = false := rfl

@[simp, go_simp] theorem Err.any_has_sentinel (id : String) (msg : GoString) (yes no : List (String × Bool))
    (iface : String) : (errorsSentinel id msg).any (Err.has yes no iface) = false := rfl

@[simp, go_simp] theorem Err.any_has_errorf (format : GoString) (args : List FmtArg) (yes no : List (String × Bool))
    (iface : String) : (errorf format args).any (Err.has yes no iface) = false := rfl

@[simp, go_simp] theorem Err.any_has_errorfW (format : GoString) (args : List FmtArg) (w : Option Err)
    (yes no : List (String × Bool)) (iface : String) :
    (errorfW format args w).any (Err.has yes no iface) = false := by
  cases w <;> rfl

/-- Go `errors.As(err, &target)` for a target of an error type `α` of a
package (`ptr` false), or of the type `*α` (`ptr` true): the first error of
that type in the walk, or `none` (Go then does not change the target). -/
def errorsAsF (α : Type) [ErrType α] (p : Bool) (e : Option Err) : Option α :=
  match e with
  | none => none
  | some e => e.chain.findSome? (Err.asType α p)

/-- `errors.As` with a target of type `α`. -/
abbrev errorsAs (α : Type) [ErrType α] (e : Option Err) : Option α := errorsAsF α false e

/-- `errors.As` with a target of type `*α`. -/
abbrev errorsAsPtr (α : Type) [ErrType α] (e : Option Err) : Option α := errorsAsF α true e

@[simp, go_simp] theorem errorsAsF_none (α : Type) [ErrType α] (p : Bool) : errorsAsF α p none = none := rfl

@[simp, go_simp] theorem errorsAsF_toErr {α : Type} [ErrType α] (x : α) :
    errorsAsF α false (toErr x) = some x := by
  cases h : ErrType.unwrap x <;>
    simp [errorsAsF, toErr, Err.chain, Err.asType, h, ErrType.ofFields_fields]

@[simp, go_simp] theorem errorsAsF_toErrPtr {α : Type} [ErrType α] (x : α) :
    errorsAsF α true (toErrPtr x) = some x := by
  cases h : ErrType.unwrap x <;>
    simp [errorsAsF, toErrPtr, Err.chain, Err.asType, h, ErrType.ofFields_fields]

/-- A value of an error type, for a target of any error type `α`: the value
if the types are the same, else what its `Unwrap` method gives. -/
@[simp, go_simp] theorem errorsAs_toErr' {α β : Type} [ErrType α] [ErrType β] (x : β) :
    errorsAsF α false (toErr x) =
      (if ErrType.name β = ErrType.name α then (ErrType.ofFields (ErrType.fields x) (ErrType.errs x) : Option α)
        else none).or (errorsAsF α false (ErrType.unwrap x)) := by
  cases hu : ErrType.unwrap x <;> by_cases hn : ErrType.name β = ErrType.name α <;>
    simp [errorsAsF, toErr, Err.chain, Err.asType, hu, hn, List.findSome?_cons] <;>
    cases ErrType.ofFields (α := α) (ErrType.fields x) (ErrType.errs x) <;> simp [Option.or]

/-- A pointer `*β` is not a value of a type `α`, nor the reverse. -/
@[simp, go_simp] theorem errorsAsPtr_toErr {α β : Type} [ErrType α] [ErrType β] (x : β) :
    errorsAsF α true (toErr x) = errorsAsF α true (ErrType.unwrap x) := by
  cases hu : ErrType.unwrap x <;>
    simp [errorsAsF, toErr, Err.chain, Err.asType, hu]

@[simp, go_simp] theorem errorsAs_toErrPtr {α β : Type} [ErrType α] [ErrType β] (x : β) :
    errorsAsF α false (toErrPtr x) = errorsAsF α false (ErrType.unwrap x) := by
  cases hu : ErrType.unwrap x <;>
    simp [errorsAsF, toErrPtr, Err.chain, Err.asType, hu]

@[simp, go_simp] theorem errorsAsPtr_toErrPtr' {α β : Type} [ErrType α] [ErrType β] (x : β) :
    errorsAsF α true (toErrPtr x) =
      (if ErrType.name β = ErrType.name α then (ErrType.ofFields (ErrType.fields x) (ErrType.errs x) : Option α)
        else none).or (errorsAsF α true (ErrType.unwrap x)) := by
  cases hu : ErrType.unwrap x <;> by_cases hn : ErrType.name β = ErrType.name α <;>
    simp [errorsAsF, toErrPtr, Err.chain, Err.asType, hu, hn, List.findSome?_cons] <;>
    cases ErrType.ofFields (α := α) (ErrType.fields x) (ErrType.errs x) <;> simp [Option.or]

@[simp, go_simp] theorem errorsAsF_errorsNew (α : Type) [ErrType α] (p : Bool) (msg : GoString) :
    errorsAsF α p (errorsNew msg) = none := by
  simp [errorsAsF, errorsNew, Err.chain, Err.asType]

@[simp, go_simp] theorem errorsAsF_sentinel (α : Type) [ErrType α] (p : Bool) (id : String) (msg : GoString) :
    errorsAsF α p (errorsSentinel id msg) = none := by
  simp [errorsAsF, errorsSentinel, Err.chain, Err.asType]

@[simp, go_simp] theorem errorsAsF_errorf (α : Type) [ErrType α] (p : Bool) (format : GoString) (args : List FmtArg) :
    errorsAsF α p (errorf format args) = none := by
  simp [errorsAsF, errorf, Err.chain, Err.asType]

@[simp, go_simp] theorem errorsAsF_errorfW (α : Type) [ErrType α] (p : Bool) (format : GoString) (args : List FmtArg)
    (w : Option Err) : errorsAsF α p (errorfW format args w) = errorsAsF α p w := by
  cases w <;> simp [errorsAsF, errorfW, Err.chain, Err.asType, List.findSome?_cons]

theorem findSome?_flatten_chain {β : Type} (l : List Err) (f : Err → Option β) :
    (l.map Err.chain).flatten.findSome? f = l.findSome? (fun x => x.chain.findSome? f) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.findSome?_append, List.findSome?_cons, ih]
    cases x.chain.findSome? f <;> rfl

theorem findSome?_filterMap_some {β γ : Type} (l : List (Option β)) (f : β → Option γ) :
    (l.filterMap id).findSome? f = l.findSome? (fun o => o.bind f) := by
  induction l with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | none => simp [ih]
    | some x =>
      simp only [List.filterMap_cons, id, List.findSome?_cons, Option.bind_some, ih]

theorem errorsAsF_some (α : Type) [ErrType α] (p : Bool) (x : Err) :
    errorsAsF α p (some x) = x.chain.findSome? (Err.asType α p) := rfl

/-- Two or more `%w`: `errors.As` looks at the errors in order. -/
@[simp, go_simp] theorem errorsAsF_errorfWs (α : Type) [ErrType α] (p : Bool) (format : GoString) (args : List FmtArg)
    (ws : List (Option Err)) : errorsAsF α p (errorfWs format args ws) = ws.findSome? (errorsAsF α p) := by
  have h : (fun o : Option Err => o.bind (fun x => x.chain.findSome? (Err.asType α p))) = errorsAsF α p := by
    funext o; cases o <;> rfl
  simp only [errorfWs, errorsAsF_some, Err.chain, List.findSome?_cons, Err.asType,
    findSome?_flatten_chain, findSome?_filterMap_some, h]

/-! ## errors.Unwrap -/

/-- Go `errors.Unwrap(err)`: the result of the `Unwrap() error` method, or
nil. `fmt.Errorf` with two or more `%w` and `errors.Join` have an
`Unwrap() []error` method, so `errors.Unwrap` gives nil for them. -/
def errorsUnwrap : Option Err → Option Err
  | some (.wrap _ w) => w
  | some (.val _ _ _ _ _ u) => u
  | _ => none

@[simp, go_simp] theorem errorsUnwrap_none : errorsUnwrap none = none := rfl
@[simp, go_simp] theorem errorsUnwrap_errorsNew (msg : GoString) : errorsUnwrap (errorsNew msg) = none := rfl
@[simp, go_simp] theorem errorsUnwrap_sentinel (id : String) (msg : GoString) :
    errorsUnwrap (errorsSentinel id msg) = none := rfl
@[simp, go_simp] theorem errorsUnwrap_errorf (format : GoString) (args : List FmtArg) :
    errorsUnwrap (errorf format args) = none := rfl
@[simp, go_simp] theorem errorsUnwrap_errorfW (format : GoString) (args : List FmtArg) (w : Option Err) :
    errorsUnwrap (errorfW format args w) = w := rfl
@[simp, go_simp] theorem errorsUnwrap_errorfWs (format : GoString) (args : List FmtArg) (ws : List (Option Err)) :
    errorsUnwrap (errorfWs format args ws) = none := rfl
@[simp, go_simp] theorem errorsUnwrap_toErr {α : Type} [ErrType α] (x : α) :
    errorsUnwrap (toErr x) = ErrType.unwrap x := rfl
@[simp, go_simp] theorem errorsUnwrap_toErrPtr {α : Type} [ErrType α] (x : α) :
    errorsUnwrap (toErrPtr x) = ErrType.unwrap x := rfl

/-! ## errors.Join -/

/-- Go `errors.Join(errs...)`: nil if each error is nil, else an error that
wraps the errors that are not nil. -/
def errorsJoin (errs : List (Option Err)) : Option Err :=
  match errs.filterMap id with
  | [] => none
  | l => some (.join l)

@[simp, go_simp] theorem errorsJoin_eq_none (errs : List (Option Err)) : errorsJoin errs = none ↔ ∀ e ∈ errs, e = none := by
  unfold errorsJoin
  constructor
  · intro h
    split at h
    · rename_i hl
      intro e he
      cases e with
      | none => rfl
      | some x =>
        have : x ∈ errs.filterMap id := List.mem_filterMap.mpr ⟨some x, he, rfl⟩
        rw [hl] at this
        cases this
    · cases h
  · intro h
    have : errs.filterMap id = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e he
      simp [h e he]
    simp [this]

@[simp, go_simp] theorem errorsJoin_isNone (errs : List (Option Err)) :
    (errorsJoin errs).isNone = errs.all (·.isNone) := by
  have := errorsJoin_eq_none errs
  apply Bool.eq_iff_iff.mpr
  simp only [Option.isNone_iff_eq_none, List.all_eq_true, this]

@[simp, go_simp] theorem Err.hasId_errorsJoin (errs : List (Option Err)) (sid : String) :
    Err.hasId (errorsJoin errs) sid = errs.any (fun e => Err.hasId e sid) := by
  unfold errorsJoin
  split
  · rename_i hl
    have := any_filterMap_some errs (fun x => x.chain.any (fun n => n.sentinel == some sid))
    rw [hl] at this
    simpa [Err.hasId] using this.symm
  · have := any_filterMap_some errs (fun x => x.chain.any (fun n => n.sentinel == some sid))
    simp only [Err.hasId, Err.chain, Err.sentinel, Option.any_some, List.any_cons, any_flatten_chain] at this ⊢
    simp [this]

@[simp, go_simp] theorem errorsUnwrap_errorsJoin (errs : List (Option Err)) :
    errorsUnwrap (errorsJoin errs) = none := by
  unfold errorsJoin
  split <;> rfl

/-- `errors.Join`: `errors.As` looks at the errors in order. -/
@[simp, go_simp] theorem errorsAsF_errorsJoin (α : Type) [ErrType α] (p : Bool) (errs : List (Option Err)) :
    errorsAsF α p (errorsJoin errs) = errs.findSome? (errorsAsF α p) := by
  have h : (fun o : Option Err => o.bind (fun x => x.chain.findSome? (Err.asType α p))) = errorsAsF α p := by
    funext o; cases o <;> rfl
  have hf := findSome?_filterMap_some errs (fun x => x.chain.findSome? (Err.asType α p))
  rw [h] at hf
  rw [← hf]
  unfold errorsJoin
  split
  · rename_i hl
    rw [hl]
    rfl
  · simp only [errorsAsF_some, Err.chain, List.findSome?_cons, Err.asType, findSome?_flatten_chain]

@[simp, go_simp] theorem Err.isStr_errorsJoin (errs : List (Option Err)) (ty : String) (s : GoString) :
    Err.isStr (errorsJoin errs) ty s = false := by
  unfold errorsJoin
  split <;> rfl

@[simp, go_simp] theorem Err.hasStr_errorsJoin (errs : List (Option Err)) (ty : String) (s : GoString) :
    Err.hasStr (errorsJoin errs) ty s = errs.any (fun e => Err.hasStr e ty s) := by
  have h := any_filterMap_some errs (fun x => x.chain.any (·.isStrVal ty s))
  unfold errorsJoin
  split
  · rename_i hl
    rw [hl] at h
    simpa [Err.hasStr] using h.symm
  · simp only [Err.hasStr, Err.chain, Err.isStrVal, Option.any_some, List.any_cons, any_flatten_chain] at h ⊢
    simp [h]

/-! ## Error types and sentinels of the standard library -/

/-- `*strconv.NumError`, the error of the `strconv` functions that parse.
`errors.As(err, &ne)` with `var ne *strconv.NumError` finds it. -/
instance : ErrType Strconv.NumError where
  name := "strconv.NumError"
  fields x := [.str x.Func, .str x.Num]
  errs x := [x.Err]
  ofFields fs es := match fs, es with
    | [.str f, .str n], [e] => some { Func := f, Num := n, Err := e }
    | _, _ => none
  ofFields_fields _ := rfl
  error x := x.text
  unwrap x := x.Err

@[simp, go_simp] theorem Strconv.NumError.toErr_eq (x : Strconv.NumError) :
    x.toErr = toErrPtr x := rfl

/-- `*exec.ExitError`, the error of a command that ran and did not succeed.
Its `Error` and `ExitCode` methods are those of the `*os.ProcessState` in it,
so the model keeps their results. Its other fields and methods (`Stderr`,
`ProcessState`, `Pid`) are not in the model. The defaults are the results for
a nil `*os.ProcessState`, as in `exec.ExitError{}`.
[Go 1.24.11, os/exec/exec.go:876–895](https://github.com/golang/go/blob/go1.24.11/src/os/exec/exec.go#L876-L895),
[os/exec_posix.go:108–146](https://github.com/golang/go/blob/go1.24.11/src/os/exec_posix.go#L108-L146) -/
structure Exec.ExitError where
  /-- What `ExitCode()` gives: the exit code, or -1 if a signal ended the process. -/
  code : Int64 := -1
  /-- What `Error()` gives, such as `exit status 1`. -/
  text : GoString := GoString.ofString "<nil>"
  deriving DecidableEq, Repr

instance : Inhabited Exec.ExitError := ⟨{}⟩

/-- `errors.As(err, &e)` with `var e *exec.ExitError` finds an `*exec.ExitError`.
It has no `Unwrap` method. -/
instance : ErrType Exec.ExitError where
  name := "os/exec.ExitError"
  fields x := [.int64 x.code, .str x.text]
  errs _ := []
  ofFields fs es := match fs, es with
    | [.int64 c, .str s], [] => some { code := c, text := s }
    | _, _ => none
  ofFields_fields _ := rfl
  error x := x.text
  unwrap _ := none

namespace Io

/-- Go `io.EOF`, a sentinel. -/
@[go_simp] def eof : Option Err := errorsSentinel "io.EOF" (GoString.ofString "EOF")
/-- Go `io.ErrUnexpectedEOF`, a sentinel. -/
@[go_simp] def errUnexpectedEOF : Option Err :=
  errorsSentinel "io.ErrUnexpectedEOF" (GoString.ofString "unexpected EOF")
/-- Go `io.ErrShortWrite`, a sentinel. -/
@[go_simp] def errShortWrite : Option Err :=
  errorsSentinel "io.ErrShortWrite" (GoString.ofString "short write")
/-- Go `io.ErrShortBuffer`, a sentinel. -/
@[go_simp] def errShortBuffer : Option Err :=
  errorsSentinel "io.ErrShortBuffer" (GoString.ofString "short buffer")
/-- Go `io.ErrNoProgress`, a sentinel. -/
@[go_simp] def errNoProgress : Option Err :=
  errorsSentinel "io.ErrNoProgress" (GoString.ofString "multiple Read calls return no data or error")
/-- Go `io.ErrClosedPipe`, a sentinel. -/
@[go_simp] def errClosedPipe : Option Err :=
  errorsSentinel "io.ErrClosedPipe" (GoString.ofString "io: read/write on closed pipe")

end Io

-- The sentinels of `io/fs`. `os.ErrNotExist` and the like are the same
-- variables, so they have the same identity.
namespace Fs

/-- Go `fs.ErrInvalid`, a sentinel. -/
@[go_simp] def errInvalid : Option Err :=
  errorsSentinel "io/fs.ErrInvalid" (GoString.ofString "invalid argument")
/-- Go `fs.ErrPermission`, a sentinel. -/
@[go_simp] def errPermission : Option Err :=
  errorsSentinel "io/fs.ErrPermission" (GoString.ofString "permission denied")
/-- Go `fs.ErrExist`, a sentinel. -/
@[go_simp] def errExist : Option Err :=
  errorsSentinel "io/fs.ErrExist" (GoString.ofString "file already exists")
/-- Go `fs.ErrNotExist`, a sentinel. -/
@[go_simp] def errNotExist : Option Err :=
  errorsSentinel "io/fs.ErrNotExist" (GoString.ofString "file does not exist")
/-- Go `fs.ErrClosed`, a sentinel. -/
@[go_simp] def errClosed : Option Err :=
  errorsSentinel "io/fs.ErrClosed" (GoString.ofString "file already closed")

end Fs

/-! ## The models that the translator calls, with their specs -/

namespace Std

/-- Go flag.ErrHelp, returned for an unregistered -h or -help.
[Go 1.24.11, flag](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L98-L101) -/
@[go_simp] def flagErrHelp : Option Err :=
  errorsSentinel "flag.ErrHelp" (GoString.ofString "flag: help requested")

/-- Go `context.Canceled`, a sentinel.
[Go 1.24.11, context](https://github.com/golang/go/blob/go1.24.11/src/context/context.go#L165-L167) -/
@[go_simp] def contextCanceled : Option Err :=
  errorsSentinel "context.Canceled" (GoString.ofString "context canceled")

/-- Go `context.DeadlineExceeded`. It is the only value of a type that no
other package can name, so it has an identity as an `errors.New` variable has.
[Go 1.24.11, context](https://github.com/golang/go/blob/go1.24.11/src/context/context.go#L169-L177) -/
@[go_simp] def contextDeadlineExceeded : Option Err :=
  errorsSentinel "context.DeadlineExceeded" (GoString.ofString "context deadline exceeded")

/-- Go `http.ErrServerClosed`, a sentinel.
[Go 1.24.11, net/http](https://github.com/golang/go/blob/go1.24.11/src/net/http/server.go#L3380-L3382) -/
@[go_simp] def httpErrServerClosed : Option Err :=
  errorsSentinel "net/http.ErrServerClosed" (GoString.ofString "http: Server closed")

/-- Go `e.ExitCode()` for an `*exec.ExitError`: the promoted method of the
`*os.ProcessState` in it. A nil `e` panics.
[Go 1.24.11, os/exec_posix.go:138–146](https://github.com/golang/go/blob/go1.24.11/src/os/exec_posix.go#L138-L146) -/
def exitErrorExitCode (e : Option Exec.ExitError) : GoM Int64 := do
  return (← Ptr.get e).code

@[spec] theorem exitErrorExitCode_spec (e : Option Exec.ExitError) :
    ⦃ e ≠ none ⦄ exitErrorExitCode e ⦃ fun r => ∃ x, e = some x ∧ r = x.code ⦄ := by
  vcgen [exitErrorExitCode]
  all_goals grind

/-- Go `errors.Is(err, target)`. -/
def errorsIs (e target : Option Err) : GoM Bool := pure (Go2Lean.errorsIs e target)

@[spec] theorem errorsIs_spec (e target : Option Err) :
    ⦃ True ⦄ errorsIs e target ⦃ fun r => r = Go2Lean.errorsIs e target ⦄ := by
  vcgen [errorsIs]

/-- Go `errors.As(err, &target)`: the result, and the new value of the
target, which does not change if the result is false. -/
def errorsAs (α : Type) [ErrType α] (e : Option Err) (target : α) : GoM (Bool × α) :=
  pure (match Go2Lean.errorsAs α e with
    | some x => (true, x)
    | none => (false, target))

@[spec] theorem errorsAs_spec (α : Type) [ErrType α] (e : Option Err) (target : α) :
    ⦃ True ⦄ errorsAs α e target
    ⦃ fun r => (r.1 = true ↔ (Go2Lean.errorsAs α e).isSome) ∧
        r.2 = (Go2Lean.errorsAs α e).getD target ⦄ := by
  vcgen [errorsAs]
  all_goals (cases h : Go2Lean.errorsAsF α false e <;> simp_all)

/-- Go `errors.Unwrap(err)`. -/
def errorsUnwrap (e : Option Err) : GoM (Option Err) := pure (Go2Lean.errorsUnwrap e)

@[spec] theorem errorsUnwrap_spec (e : Option Err) :
    ⦃ True ⦄ errorsUnwrap e ⦃ fun r => r = Go2Lean.errorsUnwrap e ⦄ := by
  vcgen [errorsUnwrap]

/-- Go `errors.Join(errs...)`. -/
def errorsJoin (errs : List (Option Err)) : GoM (Option Err) := pure (Go2Lean.errorsJoin errs)

@[spec] theorem errorsJoin_spec (errs : List (Option Err)) :
    ⦃ True ⦄ errorsJoin errs ⦃ fun r => r = Go2Lean.errorsJoin errs ⦄ := by
  vcgen [errorsJoin]

/-- Go `errors.As(err, &target)` with a target of type `*α`: the result, and
the new value of the target, which does not change if the result is false. -/
def errorsAsPtr (α : Type) [ErrType α] (e : Option Err) (target : Option α) : GoM (Bool × Option α) :=
  pure (match Go2Lean.errorsAsPtr α e with
    | some x => (true, some x)
    | none => (false, target))

@[spec] theorem errorsAsPtr_spec (α : Type) [ErrType α] (e : Option Err) (target : Option α) :
    ⦃ True ⦄ errorsAsPtr α e target
    ⦃ fun r => (r.1 = true → ∃ x, Go2Lean.errorsAsPtr α e = some x ∧ r.2 = some x) ∧
        (r.1 = false → Go2Lean.errorsAsPtr α e = none ∧ r.2 = target) ⦄ := by
  vcgen [errorsAsPtr]
  all_goals (cases h : Go2Lean.errorsAsF α true e <;> simp_all)

end Std

end Go2Lean
