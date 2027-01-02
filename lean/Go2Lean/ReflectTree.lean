import Go2Lean.Heap
import Go2Lean.Int
import Go2Lean.Str
import Go2Lean.GoSpec

open Std.WP

set_option experimental.vcgen true
set_option linter.defProp false

/-! The model of a `reflect.Value` that can write (issue #1910).

The value of the caller is a tree: no two ways lead to the same memory. That is an assumption of each
theorem about a function that uses this model (docs/trust.md). A `Value` is a place in the tree (a
path), or a copy. `permits` is the list of the operations that the model has, for each kind. Each
other one is outside the model, and a translator that uses it must refuse it.

A `Value` of Go has an address, and a path has none. After `f.Set(reflect.New(…))`, a `Value` from
below the old pointer still means the old memory. So each pointer and each slice of the tree has a
number, which is new for new memory, and a path has the numbers that it goes through. With an old
one, the operation stops with `GoError.pastLen`, which no contract permits: the model does not know
what Go does.

An operation that reads or writes the tree is in `HeapM σ`, where the state `σ` has the tree
(`HasTree`). Each other one is in `GoM`, or cannot fail.

`spike/reflect` compares each operation with the `reflect` of Go. -/

namespace Go2Lean.ReflectTree

/-! ## Types and values -/

inductive IntKind where | int | int8 | int16 | int32 | int64
  deriving Inhabited, BEq, DecidableEq
inductive UintKind where | uint | uint8 | uint16 | uint32 | uint64 | uintptr
  deriving Inhabited, BEq, DecidableEq
/-- The kinds with no values in the model. -/
inductive OtherKind where
  | float32 | float64 | complex64 | complex128 | chan | func | map | interface | unsafePointer
  deriving Inhabited, BEq, DecidableEq

/-- On a platform with 64 bits. -/
def IntKind.bits : IntKind → Nat | .int => 64 | .int8 => 8 | .int16 => 16 | .int32 => 32 | .int64 => 64
def UintKind.bits : UintKind → Nat
  | .uint => 64 | .uint8 => 8 | .uint16 => 16 | .uint32 => 32 | .uint64 => 64 | .uintptr => 64

/-- `reflect.Kind`. -/
inductive Kind where
  | invalid | bool | string | int (k : IntKind) | uint (k : UintKind) | ptr | slice | array | struct | other (k : OtherKind)
  deriving Inhabited, BEq, DecidableEq

mutual
/-- A type of Go. `name` is "" for a type with no name. Two types of Go must be the same exactly if
they are here. So whoever makes an `RTy` gives each named type a name of its own (two functions can
each have a local type `T`), and the names of hidden fields the path of their package. -/
inductive RTy where
  | bool (name : String)
  | string (name : String)
  | int (name : String) (kind : IntKind)
  | uint (name : String) (kind : UintKind)
  | ptr (name : String) (elem : RTy)
  | slice (name : String) (elem : RTy)
  | array (name : String) (len : Nat) (elem : RTy)
  | struct (name : String) (fields : List RField)
  | opaque (name : String) (kind : OtherKind)
  deriving Inhabited, BEq

/-- A field of a struct. `exported` is for the name of the field: for an embedded field that is the
name of its type. -/
structure RField where
  name : String
  exported : Bool
  embedded : Bool
  tag : String
  ty : RTy
  deriving Inhabited, BEq
end

/-- A value. The number of a pointer or a slice is for its memory: see `Step`. `list` is a struct or
an array. `nil` is the nil pointer and the nil slice. For an opaque kind the model knows only if
the value is the zero value. -/
inductive RVal where
  | bool (b : Bool)
  | string (s : GoString)
  | int (i : Int64)
  | uint (u : UInt64)
  | nil
  | ptr (id : Nat) (v : RVal)
  | slice (id : Nat) (vs : List RVal)
  | list (vs : List RVal)
  | opaque (zero : Bool)
  deriving Inhabited

def RTy.kind : RTy → Kind
  | .bool _ => .bool | .string _ => .string | .int _ k => .int k | .uint _ k => .uint k
  | .ptr .. => .ptr | .slice .. => .slice | .array .. => .array | .struct .. => .struct
  | .opaque _ k => .other k

mutual
/-- No value of the type holds memory that another value can share. -/
def RTy.flat : RTy → Bool
  | .bool _ | .string _ | .int .. | .uint .. => true
  | .ptr .. | .slice .. | .opaque .. => false
  | .array _ _ t => t.flat
  | .struct _ fs => flatFields fs
def flatFields : List RField → Bool
  | [] => true
  | ⟨_, _, _, _, t⟩ :: fs => t.flat && flatFields fs
end

mutual
/-- The model knows the values of the type, and not only if they are zero. What is behind a pointer
or a slice does not count. -/
def RTy.known : RTy → Bool
  | .opaque .. => false
  | .array _ _ t => t.known
  | .struct _ fs => knownFields fs
  | _ => true
def knownFields : List RField → Bool
  | [] => true
  | ⟨_, _, _, _, t⟩ :: fs => t.known && knownFields fs
end

mutual
def RTy.zero : RTy → RVal
  | .bool _ => .bool false
  | .string _ => .string default
  | .int .. => .int 0
  | .uint .. => .uint 0
  | .ptr .. | .slice .. => .nil
  | .array _ n t => .list (List.replicate n t.zero)
  | .struct _ fs => .list (zeroFields fs)
  | .opaque .. => .opaque true
def zeroFields : List RField → List RVal
  | [] => []
  | ⟨_, _, _, _, t⟩ :: fs => t.zero :: zeroFields fs
end

/-! ## Places in the tree -/

/-- One step of a path. A step through a pointer or a slice has the number of its memory. -/
inductive Step where
  /-- A field of a struct, or an element of an array. -/
  | item (i : Nat)
  | deref (id : Nat)
  | elem (id i : Nat)

def RVal.child : RVal → Step → Option RVal
  | .list vs, .item i => vs[i]?
  | .ptr n v, .deref m => if n = m then some v else none
  | .slice n vs, .elem m i => if n = m then vs[i]? else none
  | _, _ => none

def RVal.setChild : RVal → Step → RVal → RVal
  | .list vs, .item i, x => .list (vs.set i x)
  | .ptr n _, .deref _, x => .ptr n x
  | .slice n vs, .elem _ i, x => .slice n (vs.set i x)
  | v, _, _ => v

def RVal.get : RVal → List Step → Option RVal
  | v, [] => some v
  | v, s :: p => (v.child s).bind (·.get p)

def RVal.put : RVal → List Step → RVal → RVal
  | _, [], x => x
  | v, s :: p, x => match v.child s with
    | some c => v.setChild s (c.put p x)
    | none => v

/-- A `reflect.Value` that is not the zero `Value`. `sticky` and `embed` are the two read-only flags
of Go: `embed` is for an embedded field whose name is not exported, and the next `Field` drops it. -/
structure Place where
  ty : RTy
  path : List Step
  addr : Bool := false
  sticky : Bool := false
  embed : Bool := false

/-- A `reflect.Value`: `none` is the zero `Value`. -/
abbrev Value := Option Place

/-- The state: the tree of the caller, and a number that no memory in it ever had. -/
structure St where
  root : RVal
  next : Nat
  deriving Inhabited

/-- The state `σ` of a package has the tree. -/
class HasTree (σ : Type) where
  tree : σ → St
  setTree : σ → St → σ
  tree_setTree : ∀ h t, tree (setTree h t) = t

attribute [simp] HasTree.tree_setTree

instance : HasTree St := ⟨id, fun _ t => t, fun _ _ => rfl⟩

variable {σ : Type} [HasTree σ]

def Place.ro (v : Place) : Bool := v.sticky || v.embed

def fail {α : Type} (why : String) : GoM α := throw (.panic ("reflect: " ++ why))

/-- The operation is not in the list (`permits`): the model does not know what Go does, and no
contract permits this error. It must not be a panic: Go can go on. -/
def outside {α : Type} : GoM α := throw .pastLen

def Value.place (v : Value) : GoM Place :=
  match v with | some p => pure p | none => fail "the zero Value"

def Place.load (v : Place) : HeapM σ RVal := do
  match (HasTree.tree (← get)).root.get v.path with | some x => pure x | none => throw .pastLen

def fresh : HeapM σ Nat := modifyGet fun h =>
  let s := HasTree.tree h
  (s.next, HasTree.setTree h { s with next := s.next + 1 })

/-- `mustBeAssignable` of Go. -/
def Value.settable (v : Value) : GoM Place := do
  let p ← v.place
  if p.addr && !p.ro then pure p else fail "the Value cannot be set"

def Place.store (v : Place) (x : RVal) : HeapM σ Unit := do
  let _ ← v.load
  modify fun h =>
    let s := HasTree.tree h
    HasTree.setTree h { s with root := s.root.put v.path x }

/-! ## The operations -/

/-- `reflect.ValueOf(p)`, for the tree of a pointer, and `reflect.ValueOf(x)` for another value. -/
def valueOf (t : RTy) : Value := some { ty := t, path := [] }

def Value.Kind (v : Value) : Kind := match v with | some p => p.ty.kind | none => .invalid
def Value.IsValid (v : Value) : Bool := v.isSome
def Value.CanAddr (v : Value) : Bool := match v with | some p => p.addr | none => false
def Value.CanSet (v : Value) : Bool := match v with | some p => p.addr && !p.ro | none => false
def Value.CanInterface (v : Value) : GoM Bool := do return !(← v.place).ro

/-- `v.Interface()` for a flat type: the copy. -/
def Value.Interface (v : Value) : HeapM σ RVal := do
  let p ← v.place
  if !p.ty.flat then outside else
  if p.ro then fail "Interface of a field that is not exported" else p.load

def Value.IsNil (v : Value) : HeapM σ Bool := do
  let p ← v.place
  match p.ty with
  | .ptr .. | .slice .. => match ← p.load with | .nil => pure true | _ => pure false
  | .opaque .. => outside
  | _ => fail "IsNil"

def Value.Elem (v : Value) : HeapM σ Value := do
  let p ← v.place
  match p.ty with
  | .ptr _ t => match ← p.load with
    | .ptr n _ => pure (some { ty := t, path := p.path ++ [.deref n], addr := true, sticky := p.sticky, embed := p.embed })
    | _ => pure none
  | .opaque .. => outside -- an interface has an Elem
  | _ => fail "Elem"

def Value.NumField (v : Value) : GoM Nat := do
  match (← v.place).ty with | .struct _ fs => pure fs.length | _ => fail "NumField"

/-- `v.Type().Field(i)`: the name, the tag, and if it is exported and embedded. -/
def Value.typeField (v : Value) (i : Int) : GoM RField := do
  match (← v.place).ty with
  | .struct _ fs =>
    if i < 0 then fail "Field index" else
    match fs[i.toNat]? with | some f => pure f | none => fail "Field index"
  | _ => fail "Field"

def Value.Field (v : Value) (i : Int) : GoM Value := do
  let f ← v.typeField i
  let p ← v.place
  let hidden := !f.exported
  return some { ty := f.ty, path := p.path ++ [.item i.toNat], addr := p.addr, sticky := (p.sticky || (hidden && !f.embedded)), embed := (hidden && f.embedded) }

/-- The length of a pointer to an array is that of the array, also if the pointer is nil. -/
def Value.Len (v : Value) : HeapM σ Nat := do
  let p ← v.place
  match p.ty with
  | .array _ n _ | .ptr _ (.array _ n _) => pure n
  | .string _ => match ← p.load with | .string s => pure s.data.size | _ => pure 0
  | .slice .. => match ← p.load with | .slice _ vs => pure vs.length | _ => pure 0
  | .opaque .. => outside
  | _ => fail "Len"

/-- An element of a slice can be set also if the slice cannot. Both read-only flags become the one
that stays. -/
def Value.Index (v : Value) (i : Int) : HeapM σ Value := do
  let p ← v.place
  match p.ty with
  | .array _ n t =>
    if i < 0 || n ≤ i.toNat then fail "index out of range" else
    return some { ty := t, path := p.path ++ [.item i.toNat], addr := p.addr, sticky := p.ro }
  | .slice _ t => match ← p.load with
    | .slice m vs =>
      if i < 0 || vs.length ≤ i.toNat then fail "index out of range" else
      return some { ty := t, path := p.path ++ [.elem m i.toNat], addr := true, sticky := p.ro }
    | _ => fail "index out of range"
  | .string _ | .opaque .. => outside
  | _ => fail "Index"

def Value.getBool (v : Value) : HeapM σ Bool := do
  match ← (← v.place).load with | .bool b => pure b | _ => fail "Bool"
def Value.getInt (v : Value) : HeapM σ Int64 := do
  match ← (← v.place).load with | .int i => pure i | _ => fail "Int"
def Value.getUint (v : Value) : HeapM σ UInt64 := do
  match ← (← v.place).load with | .uint u => pure u | _ => fail "Uint"
/-- `v.String()`, which for another kind has the name of the type. -/
def Value.getString (v : Value) : HeapM σ GoString := do
  match v with | none => outside | some p => match ← p.load with | .string s => pure s | _ => outside

def truncInt (bits : Nat) (i : Int64) : Int64 := Int64.ofInt (i.toInt.bmod (2 ^ bits))
def truncUint (bits : Nat) (u : UInt64) : UInt64 := UInt64.ofNat (u.toNat % 2 ^ bits)

def Value.OverflowInt (v : Value) (i : Int64) : GoM Bool := do
  match (← v.place).ty with | .int _ k => pure (truncInt k.bits i != i) | _ => fail "OverflowInt"
def Value.OverflowUint (v : Value) (u : UInt64) : GoM Bool := do
  match (← v.place).ty with | .uint _ k => pure (truncUint k.bits u != u) | _ => fail "OverflowUint"

mutual
/-- A field with the name `_` does not count. That is so for a struct that `==` accepts too. -/
def isZero : RTy → RVal → Bool
  | .array _ _ t, .list vs => vs.all (isZero t)
  | .struct _ fs, .list vs => zeroAll fs vs
  | _, .bool b => !b
  | _, .string s => s.data.isEmpty
  | _, .int i => i == 0
  | _, .uint u => u == 0
  | _, .nil => true
  | _, .opaque z => z
  | _, _ => false
def zeroAll : List RField → List RVal → Bool
  | ⟨n, _, _, _, t⟩ :: fs, v :: vs => (isZero t v || n == "_") && zeroAll fs vs
  | _, _ => true
end

def Value.IsZero (v : Value) : HeapM σ Bool := do
  let p ← v.place
  if !p.ty.known then outside else return isZero p.ty (← p.load)

def Value.SetBool (v : Value) (b : Bool) : HeapM σ Unit := do
  let p ← v.settable
  match p.ty with | .bool _ => p.store (.bool b) | _ => fail "SetBool"
def Value.SetString (v : Value) (s : GoString) : HeapM σ Unit := do
  let p ← v.settable
  match p.ty with | .string _ => p.store (.string s) | _ => fail "SetString"
/-- The bits that do not fit are dropped. -/
def Value.SetInt (v : Value) (i : Int64) : HeapM σ Unit := do
  let p ← v.settable
  match p.ty with | .int _ k => p.store (.int (truncInt k.bits i)) | _ => fail "SetInt"
def Value.SetUint (v : Value) (u : UInt64) : HeapM σ Unit := do
  let p ← v.settable
  match p.ty with | .uint _ k => p.store (.uint (truncUint k.bits u)) | _ => fail "SetUint"

/-- `v.SetZero()`, and `v.Set(reflect.Zero(v.Type()))`. -/
def Value.SetZero (v : Value) : HeapM σ Unit := do
  let p ← v.settable
  p.store p.ty.zero

/-- `v.Set(reflect.New(v.Type().Elem()))`. The memory is new, so the value is a tree after it. -/
def Value.SetNew (v : Value) : HeapM σ Unit := do
  let p ← v.settable
  match p.ty with
  | .opaque .. => outside
  | .ptr _ t => if !t.known then outside else p.store (.ptr (← fresh) t.zero)
  | _ => fail "Set"

/-- `v.Set(reflect.MakeSlice(v.Type(), n, n))`. -/
def Value.SetMakeSlice (v : Value) (n : Int) : HeapM σ Unit := do
  let p ← v.settable
  match p.ty with
  | .slice _ t => if !t.known then outside else if n < 0 then fail "MakeSlice" else p.store (.slice (← fresh) (List.replicate n.toNat t.zero))
  | _ => fail "MakeSlice"

/-- `v.Set(reflect.ValueOf([]byte(s)))`: the slice is a new one. -/
def Value.SetBytesOf (v : Value) (s : GoString) : HeapM σ Unit := do
  let p ← v.settable
  match p.ty with
  | .slice _ (.uint "" .uint8) => p.store (.slice (← fresh) (s.data.toList.map fun b => .uint b.toUInt64))
  | .opaque .. => outside -- an interface can hold it
  | _ => fail "Set"

/-- `v.Set(x)` for two places of one flat type: a copy. -/
def Value.Set (v x : Value) : HeapM σ Unit := do
  let p ← v.settable
  let q ← x.place
  if q.ro then fail "Set from a field that is not exported" else
  if p.ty == q.ty && p.ty.flat then p.store (← q.load) else outside

/-! ## The list -/

inductive Op where
  | Kind | IsValid | CanAddr | CanSet | CanInterface | Interface | IsNil | Elem | NumField
  | typeField (i : Int) | Field (i : Int) | Len | Index (i : Int)
  | Bool | Int | Uint | String | OverflowInt (i : Int64) | OverflowUint (u : UInt64) | IsZero
  | SetBool (b : Bool) | SetString (s : GoString) | SetInt (i : Int64) | SetUint (u : UInt64)
  | SetZero | SetNew | SetMakeSlice (n : Int) | SetBytesOf (s : GoString) | Set

/-- Is the operation in the model, for a value of the type `t` (`none`: the zero `Value`)? `from` is
the type of the argument of `Set`. An operation that is not is an error of the translator, and not a
panic. -/
def permits (op : Op) (t source : Option RTy) : Bool :=
  let unknown := match t with | some (.opaque ..) => true | _ => false
  let isString := match t with | some (.string _) => true | _ => false
  match op with
  | .Kind | .IsValid | .CanAddr | .CanSet | .CanInterface => true
  | .NumField | .typeField _ | .Field _ => true
  | .Bool | .Int | .Uint | .OverflowInt _ | .OverflowUint _ => true
  | .SetBool _ | .SetString _ | .SetInt _ | .SetUint _ => true
  | .SetBytesOf _ => !unknown                    -- an `any` can hold it
  | .IsNil | .Elem | .Len => !unknown            -- a map, an interface, …
  | .Index _ => !unknown && !isString            -- a byte of a string has no place in the tree
  | .String => isString                          -- else the name of the type
  | .Interface => t.all (·.flat)                 -- else the result shares memory
  | .IsZero => t.all (·.known)
  | .SetZero => true
  | .SetNew => match t with                      -- a zero value behind the pointer
    | some (.ptr _ e) => e.known
    | _ => !unknown
  | .SetMakeSlice _ => match t with
    | some (.slice _ e) => e.known
    | _ => true
  | .Set => match t, source with                 -- else `assignTo` decides, or the two share memory
    | some t, some s => t == s && t.flat
    | _, _ => true

/-! ## What a proof knows

`vcgen` uses one lemma for each operation: its condition, its result, and the state after it. -/

omit [HasTree σ] in
theorem op_spec {α : Type} {x : HeapM σ α} (C : σ → Prop) (g : σ → α) (s : σ → σ)
    (hx : ∀ h, C h → x h = .ok (g h, s h)) (post : α → σ → Prop) (eposts : GoError → Prop) :
    Triple x (fun h => C h ∧ (C h → post (g h) (s h))) post eposts := by
  constructor
  intro h ⟨hc, hp⟩
  simp only [StateT.wp_apply_eq, StateT.run] at *
  rw [hx h hc]
  exact WPMonad.pure_le_wp_pure (m := GoM) _ _ _ (hp hc)

theorem pure_spec {α : Type} {x : GoM α} (C : Prop) (r : α) (hx : C → x = pure r)
    (post : α → Prop) (eposts : GoError → Prop) :
    Triple x (C ∧ (C → post r)) post eposts := by
  constructor
  intro ⟨hc, hp⟩
  rw [hx hc]
  exact WPMonad.pure_le_wp_pure (m := GoM) _ _ _ (hp hc)

/-- The fields of the type of `v`, if it is a struct. -/
def Value.fields : Value → List RField
  | some { ty := .struct _ fs, .. } => fs
  | _ => []

/-- The field `i` of a struct, which `v.Field(i)` gives. -/
def Value.field (v : Value) (i : Nat) : Value :=
  match v with
  | some { ty := .struct _ fs, path, addr, sticky, .. } => match fs[i]? with
    | some f => some { ty := f.ty, path := path ++ [.item i], addr := addr, sticky := (sticky || (!f.exported && !f.embedded)), embed := (!f.exported && f.embedded) }
    | none => none
  | _ => none

/-- What the tree has at the place of `v`. It is `none` for the zero `Value`, and for old memory. -/
def Value.at (v : Value) (t : St) : Option RVal := v.bind fun p => t.root.get p.path

def Value.path : Value → List Step
  | some p => p.path
  | none => []

/-- The tree after a write of `x` at the place of `v`. -/
def St.set (t : St) (v : Value) (x : RVal) : St := { t with root := t.root.put v.path x }

/-- `v.Elem()` of a pointer. -/
def Value.elem (v : Value) (t : St) : Value :=
  match v, v.at t with
  | some { ty := .ptr _ e, path, sticky, embed, .. }, some (.ptr n _) =>
    some { ty := e, path := path ++ [.deref n], addr := true, sticky := sticky, embed := embed }
  | _, _ => none

@[spec] def NumField_spec (v : Value) := pure_spec (x := v.NumField)
  (v.Kind = .struct) v.fields.length (by
    intro hv
    rcases v with _ | ⟨t, p, a, s, e⟩
    · simp [Value.Kind] at hv
    · cases t <;> simp_all [Value.Kind, RTy.kind, Value.NumField, Value.place, Value.fields])

@[spec] def Field_spec (v : Value) (i : Int) := pure_spec (x := v.Field i)
  (v.Kind = .struct ∧ 0 ≤ i ∧ i < v.fields.length) (v.field i.toNat) (by
    intro ⟨hv, h0, h1⟩
    rcases v with _ | ⟨t, p, a, s, e⟩
    · simp [Value.Kind] at hv
    · cases t <;> simp_all [Value.Kind, RTy.kind]
      rename_i n fs
      simp only [Value.fields] at h1
      have hl : i.toNat < fs.length := by omega
      obtain ⟨f, he⟩ : ∃ f, fs[i.toNat]? = some f := ⟨_, List.getElem?_eq_getElem hl⟩
      have hn : ¬ i < 0 := by omega
      simp [he, hn, Value.Field, Value.typeField, Value.place, Value.field])

@[spec] def Elem_spec (v : Value) := op_spec (x := (v.Elem : HeapM σ Value))
  (fun h => v.Kind = .ptr ∧ v.at (HasTree.tree h) ≠ none) (fun h => v.elem (HasTree.tree h)) (fun h => h) (by
    intro h ⟨hk, hg⟩
    rcases v with _ | ⟨t, p, a, s, e⟩
    · simp [Value.Kind] at hk
    · cases t <;> simp_all [Value.Kind, RTy.kind]
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hg
      simp only [Value.at, Option.bind_some] at hy
      cases y <;> simp [Value.Elem, Value.place, Place.load, Value.elem, Value.at, hy, bind, StateT.bind, pure, StateT.pure,
        Except.bind, Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift])

@[spec] def SetString_spec (v : Value) (t : GoString) := op_spec (x := (v.SetString t : HeapM σ Unit))
  (fun h => v.CanSet = true ∧ v.Kind = .string ∧ v.at (HasTree.tree h) ≠ none) (fun _ => ())
  (fun h => HasTree.setTree h ((HasTree.tree h).set v (.string t))) (by
    intro h ⟨hs, hk, hg⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hg
    rcases v with _ | ⟨ty, p, a, s, e⟩
    · simp [Value.CanSet] at hs
    · simp only [Value.at, Option.bind_some] at hy
      cases ty <;> simp_all [Value.Kind, RTy.kind, Value.CanSet, Value.SetString, Value.settable, Value.place,
        Place.store, Place.load, Place.ro, Value.path, St.set, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get,
        liftM, monadLift, MonadLift.monadLift, StateT.lift])

/-! ## Writes and places -/

theorem child_setChild {v c : RVal} {s : Step} (x : RVal) (h : v.child s = some c) :
    (v.setChild s x).child s = some x := by
  cases v <;> cases s <;> simp_all [RVal.child, RVal.setChild]
  · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp h.2).1
  · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1

theorem child_setChild_ne {v c : RVal} {s t : Step} (x : RVal) (hc : v.child s = some c) (h : s ≠ t) :
    (v.setChild s x).child t = v.child t := by
  cases v <;> cases s <;> cases t <;> simp_all [RVal.child, RVal.setChild] <;> split <;> simp_all

/-- A place has what was written to it. -/
theorem get_put {v : RVal} {p : List Step} (x : RVal) (h : v.get p ≠ none) :
    (v.put p x).get p = some x := by
  induction p generalizing v with
  | nil => rfl
  | cons s p ih =>
    simp only [RVal.get, ne_eq] at h ⊢
    cases hc : v.child s with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      simp [RVal.put, hc, child_setChild _ hc, ih h]

/-- Two paths that part: no one is the start of the other. -/
def Apart : List Step → List Step → Prop
  | s :: p, t :: q => s ≠ t ∨ (s = t ∧ Apart p q)
  | _, _ => False

/-- A write leaves each place that is apart from it. -/
theorem get_put_apart {v : RVal} {p q : List Step} (x : RVal) (h : Apart p q) :
    (v.put p x).get q = v.get q := by
  induction p generalizing v q with
  | nil => cases q <;> simp [Apart] at h
  | cons s p ih =>
    cases q with
    | nil => simp [Apart] at h
    | cons t q =>
      simp only [RVal.put]
      cases hc : v.child s with
      | none => rfl
      | some c =>
        rcases h with h | ⟨rfl, h⟩
        · simp [RVal.get, child_setChild_ne _ hc h]
        · simp [RVal.get, child_setChild _ hc, hc, ih h]

theorem apart_append {p q r : List Step} (h : Apart q r) : Apart (p ++ q) (p ++ r) := by
  induction p with
  | nil => exact h
  | cons s p ih => exact Or.inr ⟨rfl, ih⟩

theorem path_field {v : Value} {k : Nat} (hv : v.Kind = .struct) (h : k < v.fields.length) :
    (v.field k).path = v.path ++ [.item k] := by
  rcases v with _ | ⟨ty, p, a, s, e⟩
  · simp [Value.Kind] at hv
  · cases ty <;> simp_all [Value.Kind, RTy.kind]
    simp only [Value.fields] at h
    simp [Value.field, Value.path, List.getElem?_eq_getElem h]

/-- After a write of the field `i`, the field has the value. -/
theorem at_set_field {v : Value} {i : Nat} {t : St} {x : RVal}
    (hg : (v.field i).at t ≠ none) : (v.field i).at (t.set (v.field i) x) = some x := by
  cases hf : v.field i with
  | none => simp [hf, Value.at] at hg
  | some p => simp only [hf, Value.at, St.set, Value.path, Option.bind_some] at *; exact get_put x hg

/-- After a write of the field `i`, each other field is as before. -/
theorem at_set_field_ne {v : Value} {i k : Nat} {t : St} {x : RVal} (hv : v.Kind = .struct)
    (h : i < v.fields.length) (hk : k < v.fields.length) (hik : i ≠ k) :
    (v.field k).at (t.set (v.field i) x) = (v.field k).at t := by
  have hp := path_field hv h
  have hq := path_field hv hk
  cases hf : v.field k with
  | none => rfl
  | some q =>
    simp only [hf, Value.at, St.set, Option.bind_some, Value.path] at *
    rw [hp, hq]
    exact get_put_apart x (apart_append (Or.inl (by simpa using hik)))

/-! ## The operations as the translator calls them -/

/-- The number that Go gives a kind. -/
def Kind.num : Kind → UInt64
  | .invalid => 0 | .bool => 1 | .string => 24 | .ptr => 22 | .slice => 23 | .array => 17 | .struct => 25
  | .int k => match k with | .int => 2 | .int8 => 3 | .int16 => 4 | .int32 => 5 | .int64 => 6
  | .uint k => match k with
    | .uint => 7 | .uint8 => 8 | .uint16 => 9 | .uint32 => 10 | .uint64 => 11 | .uintptr => 12
  | .other k => match k with
    | .float32 => 13 | .float64 => 14 | .complex64 => 15 | .complex128 => 16 | .chan => 18 | .func => 19
    | .interface => 20 | .map => 21 | .unsafePointer => 26

theorem Kind.num_inj {a b : Kind} (h : a.num = b.num) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Kind.num] at h; done) | skip
  all_goals (rename_i k; cases k <;> first | (simp [Kind.num] at h; done) | skip)
  all_goals (rename_i k; cases k <;> first | rfl | (simp [Kind.num] at h; done))

@[go_simp] theorem Kind.num_struct (k : Kind) : (k.num = 25) = (k = .struct) :=
  propext ⟨fun h => Kind.num_inj (b := .struct) h, fun h => h ▸ rfl⟩
@[go_simp] theorem Kind.num_ptr (k : Kind) : (k.num = 22) = (k = .ptr) :=
  propext ⟨fun h => Kind.num_inj (b := .ptr) h, fun h => h ▸ rfl⟩
@[go_simp] theorem Kind.num_string (k : Kind) : (k.num = 24) = (k = .string) :=
  propext ⟨fun h => Kind.num_inj (b := .string) h, fun h => h ▸ rfl⟩

/-- `v.Kind()` -/
def Value.goKind (v : Value) : UInt64 := v.Kind.num
@[go_simp] theorem Value.goKind_eq (v : Value) : v.goKind = v.Kind.num := rfl

/-- `v.NumField()` -/
def Value.goNumField (v : Value) : GoM Int64 := do return Int64.ofNat (← v.NumField)

/-- `v.Field(i)` -/
def Value.goField (v : Value) (i : Int64) : GoM Value := v.Field i.toInt

@[spec] theorem goNumField_spec (v : Value) (post : Int64 → Prop) (eposts : GoError → Prop) :
    Triple v.goNumField ((v.Kind = .struct ∧ v.fields.length < 2 ^ 63) ∧
      ∀ n : Int64, n.toInt = v.fields.length → post n) post eposts := by
  constructor
  intro ⟨⟨hk, hl⟩, hp⟩
  have e : v.goNumField = pure (Int64.ofNat v.fields.length) := by
    rcases v with _ | ⟨t, p, a, s, e⟩
    · simp [Value.Kind] at hk
    · cases t <;> simp_all [Value.Kind, RTy.kind, Value.goNumField, Value.NumField, Value.place, Value.fields]
  rw [e]
  refine WPMonad.pure_le_wp_pure (m := GoM) _ _ _ (hp _ ?_)
  rw [Int64.toInt_ofNat_of_lt hl]

@[spec] def goField_spec (v : Value) (i : Int64) := pure_spec (x := v.goField i)
  (v.Kind = .struct ∧ 0 ≤ i.toInt ∧ i.toInt < v.fields.length) (v.field i.toInt.toNat) (by
    intro h
    have := (Field_spec v i.toInt (fun r => r = v.field i.toInt.toNat) (fun _ => False)).1 ⟨h, fun _ => rfl⟩
    obtain ⟨hk, h0, h1⟩ := h
    simp only [Value.goField]
    rcases v with _ | ⟨t, p, a, s, e⟩
    · simp [Value.Kind] at hk
    · cases t <;> simp_all [Value.Kind, RTy.kind]
      rename_i n fs
      simp only [Value.fields] at h1
      have hl : i.toInt.toNat < fs.length := by omega
      obtain ⟨f, he⟩ : ∃ f, fs[i.toInt.toNat]? = some f := ⟨_, List.getElem?_eq_getElem hl⟩
      have hn : ¬ i.toInt < 0 := by omega
      simp only [Int64.toNat_toInt] at he
      simp [he, hn, Value.Field, Value.typeField, Value.place, Value.field])

/-! ## The value of the caller -/

mutual
/-- `v` is a value of the type, and each number in it is less than `next`. -/
def RTy.has (next : Nat) : RTy → RVal → Prop
  | .bool _, v => ∃ b, v = .bool b
  | .string _, v => ∃ s, v = .string s
  | .int _ k, v => ∃ i, v = .int i ∧ truncInt k.bits i = i
  | .uint _ k, v => ∃ u, v = .uint u ∧ truncUint k.bits u = u
  | .ptr _ t, v => v = .nil ∨ ∃ n x, v = .ptr n x ∧ n < next ∧ t.has next x
  | .slice _ t, v => v = .nil ∨ ∃ n xs, v = .slice n xs ∧ n < next ∧ xs.length < 2 ^ 63 ∧ ∀ x ∈ xs, t.has next x
  | .array _ n t, v => ∃ xs, v = .list xs ∧ xs.length = n ∧ ∀ x ∈ xs, t.has next x
  | .struct _ fs, v => ∃ xs, v = .list xs ∧ xs.length = fs.length ∧ fs.length < 2 ^ 63 ∧ fieldsHave next fs xs
  | .opaque .., v => ∃ z, v = .opaque z
def fieldsHave (next : Nat) : List RField → List RVal → Prop
  | ⟨_, _, _, _, t⟩ :: fs, x :: xs => t.has next x ∧ fieldsHave next fs xs
  | _, _ => True
end

/-- What `reflect.ValueOf` gives for an argument of the caller: the zero `Value` for a nil
interface, or a value of its type, as a tree. This is what a theorem assumes of the caller. -/
def Arg (v : Value) (t : St) : Prop :=
  v = none ∨ ∃ ty : RTy, v = valueOf ty ∧ ty.has t.next t.root

theorem fieldsHave_get {next : Nat} {fs : List RField} {xs : List RVal} (h : fieldsHave next fs xs)
    {i : Nat} {f : RField} {x : RVal} (hf : fs[i]? = some f) (hx : xs[i]? = some x) : f.ty.has next x := by
  induction fs generalizing xs i with
  | nil => simp at hf
  | cons g fs ih =>
    obtain ⟨_, _, _, _, t⟩ := g
    cases xs with
    | nil => simp at hx
    | cons y xs =>
      simp only [fieldsHave] at h
      cases i with
      | zero => simp at hf hx; subst hf; subst hx; exact h.1
      | succ i => exact ih h.2 (by simpa using hf) (by simpa using hx)

/-- An argument is a place that the tree has. -/
theorem Arg.at_ne {v : Value} {t : St} (h : Arg v t) (hv : v ≠ none) : v.at t ≠ none := by
  rcases h with h | ⟨ty, rfl, _⟩
  · exact absurd h hv
  · simp [valueOf, Value.at, RVal.get]

/-- What a place in the tree has is a value of its type. -/
def Value.ok (v : Value) (t : St) : Prop :=
  ∃ p x, v = some p ∧ v.at t = some x ∧ p.ty.has t.next x

theorem Arg.ok {v : Value} {t : St} (h : Arg v t) (hv : v ≠ none) : v.ok t := by
  rcases h with h | ⟨ty, rfl, h⟩
  · exact absurd h hv
  · exact ⟨_, _, rfl, by simp [valueOf, Value.at, RVal.get], h⟩

theorem Value.ok.at_ne {v : Value} {t : St} (h : v.ok t) : v.at t ≠ none := by
  obtain ⟨_, _, _, h, _⟩ := h; simp [h]

theorem get_append (v : RVal) (p q : List Step) : v.get (p ++ q) = (v.get p).bind (·.get q) := by
  induction p generalizing v with
  | nil => rfl
  | cons s p ih => simp only [List.cons_append, RVal.get]; cases v.child s <;> simp [ih]

/-- The value behind a pointer that is not nil. -/
theorem Value.ok.elem {v : Value} {t : St} (h : v.ok t) (hn : v.elem t ≠ none) : (v.elem t).ok t := by
  obtain ⟨p, x, rfl, hx, hh⟩ := h
  obtain ⟨ty, path, addr, sticky, embed⟩ := p
  cases ty <;> simp_all [Value.elem]
  cases x <;> simp_all
  rename_i e n y
  simp only [RTy.has] at hh
  rcases hh with hh | ⟨m, z, hz, _, hh⟩
  · cases hh
  · cases hz
    refine ⟨_, y, rfl, ?_, hh⟩
    simp only [Value.at, Option.bind_some] at hx ⊢
    simp [get_append, hx, RVal.get, RVal.child]

/-- A field of a struct. -/
theorem Value.ok.field {v : Value} {t : St} (h : v.ok t) (hs : v.Kind = .struct) {i : Nat}
    (hi : i < v.fields.length) : (v.field i).ok t := by
  obtain ⟨p, x, rfl, hx, hh⟩ := h
  obtain ⟨ty, path, addr, sticky, embed⟩ := p
  cases ty <;> simp_all [Value.Kind, RTy.kind]
  rename_i nm fs
  simp only [Value.fields] at hi
  simp only [RTy.has] at hh
  obtain ⟨xs, rfl, hl, _, hf⟩ := hh
  have hi' : i < xs.length := by omega
  simp only [Value.at, Option.bind_some] at hx
  refine ⟨{ ty := fs[i].ty, path := path ++ [.item i], addr := addr, sticky := (sticky || (!fs[i].exported && !fs[i].embedded)), embed := (!fs[i].exported && fs[i].embedded) },
    xs[i], by simp only [Value.field, List.getElem?_eq_getElem hi], ?_, fieldsHave_get hf (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')⟩
  simp [Value.field, Value.at, List.getElem?_eq_getElem hi, get_append, hx, RVal.get, RVal.child]

theorem Value.ok.fields_lt {v : Value} {t : St} (h : v.ok t) (hs : v.Kind = .struct) : v.fields.length < 2 ^ 63 := by
  obtain ⟨p, x, rfl, hx, hh⟩ := h
  obtain ⟨ty, path, addr, sticky, embed⟩ := p
  cases ty <;> simp_all [Value.Kind, RTy.kind]
  simp only [RTy.has] at hh
  obtain ⟨_, _, _, h, _⟩ := hh
  exact h

end Go2Lean.ReflectTree
