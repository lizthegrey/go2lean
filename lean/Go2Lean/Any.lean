/-
The Go type `any`: one type for all packages (issue #1618).

**One form for each dynamic type.** A Go value has exactly one form here, and it
depends only on the dynamic type of the value:

- a basic type has a case of its own;
- a type that implements `error` is always `err`, also when it was not an `error`
  before, and a nil `error` is the nil `any`;
- another named type is `named`, with its import path and name, which no other type
  has, and its fields, or its value as one field. Each of them has the form of its own
  type, so a field `K Kind` is a `Kind` and not an `int`;
- an interface value has the form of the value that it holds.

If one type had two forms, `x.(T)` would give a wrong answer for one of them.

The translator chooses the form (`AnyForm`) by the Go type. It is not a type class,
because `type Kind int` is an abbreviation of `Int64` in Lean: a class would give a
`Kind` the form of an `int`, and `any(Kind(1)).(int)` would succeed.
-/
import Go2Lean.Errors

open Std.WP

namespace Go2Lean

/-- A value of type `any`. The values that no Go value has, such as a `named` with
too few fields, are not equal to the form of any value: `AnyForm.of` gives `none`. -/
inductive GoAny where
  | nil
  | bool (v : Bool)
  | int (v : Int64)
  | int8 (v : Int8)
  | int16 (v : Int16)
  | int32 (v : Int32)
  | int64 (v : Int64)
  | uint (v : UInt64)
  | uint8 (v : UInt8)
  | uint16 (v : UInt16)
  | uint32 (v : UInt32)
  | uint64 (v : UInt64)
  | uintptr (v : UInt64)
  | string (v : GoString)
  /-- A float. Two of them have no equality here: a NaN is not equal to itself. -/
  | float64 (v : Float)
  | float32 (v : Float32)
  | err (v : Err)
  /-- A named type that is not an error type: its import path and name, and its fields. A slice
  of a basic type has one too, with its Go type as the name (`[]int`) and a `list` as the field. -/
  | named (type : String) (fields : List GoAny)
  /-- A slice or an array, as a field or an element. It does not say the type of its elements. -/
  | list (vs : List GoAny)
  /-- A pointer that is not nil, as a field or an element. -/
  | ptr (v : GoAny)
  deriving Repr, Inhabited

@[simp, go_simp] def GoAny.isNil : GoAny → Bool
  | .nil => true
  | _ => false

/-- An `error` as an `any`: a nil error is a nil `any`. -/
@[simp, go_simp] def GoAny.ofError : Option Err → GoAny
  | none => .nil
  | some e => .err e

/-- The error that an `any` holds, if its dynamic type implements `error`. -/
@[simp, go_simp] def GoAny.toError : GoAny → Option Err
  | .err e => some e
  | _ => none

/-- The form of the values of a Go type in an `any`: `to` is the conversion `any(x)`,
and `of` is the assertion `x.(T)`. -/
structure AnyForm (α : Type) where
  to : α → GoAny
  of : GoAny → Option α
  /-- The assertion gives back the value. -/
  of_to : ∀ x, of (to x) = some x

namespace AnyForm

attribute [simp, go_simp] of_to

/-! The forms of the basic types. -/

@[simp, go_simp] def bool : AnyForm Bool := ⟨.bool, fun | .bool v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def int : AnyForm Int64 := ⟨.int, fun | .int v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def int8 : AnyForm Int8 := ⟨.int8, fun | .int8 v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def int16 : AnyForm Int16 := ⟨.int16, fun | .int16 v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def int32 : AnyForm Int32 := ⟨.int32, fun | .int32 v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def int64 : AnyForm Int64 := ⟨.int64, fun | .int64 v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def uint : AnyForm UInt64 := ⟨.uint, fun | .uint v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def uint8 : AnyForm UInt8 := ⟨.uint8, fun | .uint8 v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def uint16 : AnyForm UInt16 := ⟨.uint16, fun | .uint16 v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def uint32 : AnyForm UInt32 := ⟨.uint32, fun | .uint32 v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def uint64 : AnyForm UInt64 := ⟨.uint64, fun | .uint64 v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def uintptr : AnyForm UInt64 := ⟨.uintptr, fun | .uintptr v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def string : AnyForm GoString := ⟨.string, fun | .string v => some v | _ => none, fun _ => rfl⟩

@[simp, go_simp] def float64 : AnyForm Float := ⟨.float64, fun | .float64 v => some v | _ => none, fun _ => rfl⟩
@[simp, go_simp] def float32 : AnyForm Float32 := ⟨.float32, fun | .float32 v => some v | _ => none, fun _ => rfl⟩

/-- A field of type `error`. -/
@[simp, go_simp] def error : AnyForm (Option Err) :=
  ⟨GoAny.ofError, fun | .nil => some none | .err e => some (some e) | _ => none, fun x => by cases x <;> rfl⟩

/-- A field of type `any`: it has the form of the value that it holds. -/
@[simp, go_simp] def any : AnyForm GoAny := ⟨fun x => x, some, fun _ => rfl⟩

/-- A slice, as a field or an element. -/
def slice {α : Type} (f : AnyForm α) : AnyForm (Slice α) where
  to s := .list (s.data.toList.map f.to)
  of
    | .list vs => (vs.mapM f.of).bind fun l =>
      if h : l.toArray.size < 2 ^ 63 then some ⟨l.toArray, h⟩ else none
    | _ => none
  of_to s := by
    have h : ∀ l : List α, (l.map f.to).mapM f.of = some l := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    have hs := s.size_lt
    simp [h, hs]

/-- A pointer, as a field or an element. -/
def ptr {α : Type} (f : AnyForm α) : AnyForm (Option α) where
  to
    | none => .nil
    | some v => .ptr (f.to v)
  of
    | .nil => some none
    | .ptr v => (f.of v).map some
    | _ => none
  of_to x := by cases x <;> simp

/-- A named type that is not a struct: `type Kind int`. -/
@[simp, go_simp] def named {α : Type} (type : String) (f : AnyForm α) : AnyForm α where
  to x := .named type [f.to x]
  of
    | .named n [v] => if n = type then f.of v else none
    | _ => none
  of_to x := by simp

/-- A value of another named type is not a value of this one. -/
theorem named_of_ne {α : Type} {type n : String} (f : AnyForm α) (fs : List GoAny) (h : n ≠ type) :
    (named type f).of (.named n fs) = none := by
  match fs with
  | [] => rfl
  | [_] => simp [named, h]
  | _ :: _ :: _ => rfl

end AnyForm

/-- `x.(I)` for a value of a named type that the package does not know: another
package can give one. The model does not know if the type implements `I`, whose methods
are the text `iface`. The compiled stand-in says that it does not. -/
opaque GoAny.dynImplements : String → String → Bool :=
  fun iface type => placeholderOn "dynImplements" (iface, type) fun _ => false

/-- If a named type implements an interface: `yes` and `no` are the types that the
package knows, by name. -/
@[simp, go_simp] def GoAny.implements (yes no : List String) (iface type : String) : Bool :=
  if yes.contains type then true else if no.contains type then false else GoAny.dynImplements iface type

end Go2Lean
