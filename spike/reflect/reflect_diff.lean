import Go2Lean
open Go2Lean Go2Lean.ReflectTree

/-! The Lean side of the test of `Go2Lean.ReflectTree` (`lean/Go2Lean/ReflectTree.lean`) (issue #1910).

`lake env lean --run spike/reflect/reflect_diff.lean FILE` runs the operations in `FILE`.
`diff_test.go` writes the file, runs the same operations with the `reflect` of Go, and compares. -/

namespace spike.reflect.diff

abbrev Toks := List String

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhex : List Char → List UInt8
  | a :: b :: cs => UInt8.ofNat (hexVal a * 16 + hexVal b) :: unhex cs
  | _ => []

def goString (w : String) : GoString :=
  let bs := (unhex w.toList).toArray
  if h : bs.size < 2 ^ 63 then ⟨bs, h⟩ else default

def hex (s : GoString) : String :=
  String.join (s.data.toList.map fun b =>
    let d := Nat.toDigits 16 b.toNat
    String.ofList (if d.length == 1 then '0' :: d else d))

/-- `-` is the empty name. -/
def name (w : String) : String := if w == "-" then "" else w

def intKinds : List IntKind := [.int, .int8, .int16, .int32, .int64]
def uintKinds : List UintKind := [.uint, .uint8, .uint16, .uint32, .uint64, .uintptr]
def otherKinds : List OtherKind :=
  [.float32, .float64, .complex64, .complex128, .chan, .func, .map, .interface, .unsafePointer]

/-- The name of a kind in Go. -/
def kindText : Kind → String
  | .invalid => "invalid" | .bool => "bool" | .string => "string" | .ptr => "ptr" | .slice => "slice"
  | .array => "array" | .struct => "struct"
  | .int k => match k with
    | .int => "int" | .int8 => "int8" | .int16 => "int16" | .int32 => "int32" | .int64 => "int64"
  | .uint k => match k with
    | .uint => "uint" | .uint8 => "uint8" | .uint16 => "uint16" | .uint32 => "uint32" | .uint64 => "uint64"
    | .uintptr => "uintptr"
  | .other k => match k with
    | .float32 => "float32" | .float64 => "float64" | .complex64 => "complex64" | .complex128 => "complex128"
    | .chan => "chan" | .func => "func" | .map => "map" | .interface => "interface"
    | .unsafePointer => "unsafe.Pointer"

partial def parseTy : Toks → Option (RTy × Toks)
  | "bool" :: n :: r => some (.bool (name n), r)
  | "string" :: n :: r => some (.string (name n), r)
  | "int" :: n :: k :: r => do
    return (.int (name n) (← intKinds.find? fun i => kindText (.int i) == k), r)
  | "uint" :: n :: k :: r => do
    return (.uint (name n) (← uintKinds.find? fun u => kindText (.uint u) == k), r)
  | "opaque" :: n :: k :: r => do
    return (.opaque (name n) (← otherKinds.find? fun o => kindText (.other o) == k), r)
  | "ptr" :: n :: r => do let (t, r) ← parseTy r; return (.ptr (name n) t, r)
  | "slice" :: n :: r => do let (t, r) ← parseTy r; return (.slice (name n) t, r)
  | "array" :: n :: l :: r => do let (t, r) ← parseTy r; return (.array (name n) l.toNat! t, r)
  | "struct" :: n :: r => do let (fs, r) ← fields r; return (.struct (name n) fs, r)
  | _ => none
where
  fields : Toks → Option (List RField × Toks)
    | ")" :: r => some ([], r)
    | n :: x :: e :: tag :: r => do
      let (ty, r) ← parseTy r
      let (fs, r) ← fields r
      return ({ name := n, exported := x == "1", embedded := e == "1", tag := name tag, ty } :: fs, r)
    | _ => none

partial def parseVal : Toks → Option (RVal × Toks)
  | "b0" :: r => some (.bool false, r)
  | "b1" :: r => some (.bool true, r)
  | "o0" :: r => some (.opaque false, r)
  | "o1" :: r => some (.opaque true, r)
  | "nil" :: r => some (.nil, r)
  | "s" :: w :: r => some (.string (goString (name w)), r)
  | "i" :: w :: r => some (.int (Int64.ofInt w.toInt!), r)
  | "u" :: w :: r => some (.uint (UInt64.ofNat w.toNat!), r)
  | "&" :: r => do let (v, r) ← parseVal r; return (.ptr 0 v, r)
  | "(" :: r => do let (vs, r) ← items r; return (.list vs, r)
  | "[" :: r => do let (vs, r) ← items r; return (.slice 0 vs, r)
  | _ => none
where
  items : Toks → Option (List RVal × Toks)
    | ")" :: r => some ([], r)
    | r => do
      let (v, r) ← parseVal r
      let (vs, r) ← items r
      return (v :: vs, r)

partial def RVal.show : RVal → String
  | .bool b => if b then "b1" else "b0"
  | .opaque z => if z then "o1" else "o0"
  | .nil => "nil"
  | .string s => "s " ++ (if s.data.isEmpty then "-" else hex s)
  | .int i => s!"i {i.toInt}"
  | .uint u => s!"u {u.toNat}"
  | .ptr _ v => "& " ++ RVal.show v
  | .slice _ vs => String.join ("[ " :: vs.map fun v => RVal.show v ++ " ") ++ ")"
  | .list vs => String.join ("( " :: vs.map fun v => RVal.show v ++ " ") ++ ")"

def parseOp : Toks → Option Op
  | ["Kind"] => some .Kind | ["IsValid"] => some .IsValid | ["CanAddr"] => some .CanAddr
  | ["CanSet"] => some .CanSet | ["CanInterface"] => some .CanInterface
  | ["Interface"] => some .Interface | ["IsNil"] => some .IsNil | ["Elem"] => some .Elem
  | ["NumField"] => some .NumField | ["typeField", i] => some (.typeField i.toInt!)
  | ["Field", i] => some (.Field i.toInt!) | ["Len"] => some .Len
  | ["Index", i] => some (.Index i.toInt!) | ["Bool"] => some .Bool | ["Int"] => some .Int
  | ["Uint"] => some .Uint | ["String"] => some .String
  | ["OverflowInt", i] => some (.OverflowInt (Int64.ofInt i.toInt!))
  | ["OverflowUint", u] => some (.OverflowUint (UInt64.ofNat u.toNat!))
  | ["IsZero"] => some .IsZero | ["SetBool", b] => some (.SetBool (b == "true"))
  | ["SetString", s] => some (.SetString (goString (name s)))
  | ["SetInt", i] => some (.SetInt (Int64.ofInt i.toInt!))
  | ["SetUint", u] => some (.SetUint (UInt64.ofNat u.toNat!))
  | ["SetZero"] => some .SetZero | ["SetNew"] => some .SetNew
  | ["SetMakeSlice", n] => some (.SetMakeSlice n.toInt!)
  | ["SetBytesOf", s] => some (.SetBytesOf (goString (name s)))
  | ["Set"] => some .Set
  | _ => none

abbrev M := HeapM St

/-- What a `Value` is, without its value. -/
def Value.show (v : Value) : String :=
  s!"{kindText v.Kind} {v.CanAddr} {v.CanSet} {v.elim false (·.ro)}"

def run (v x : Value) : Op → M String
  | .Kind => pure (kindText v.Kind)
  | .IsValid => pure s!"{v.IsValid}"
  | .CanAddr => pure s!"{v.CanAddr}"
  | .CanSet => pure s!"{v.CanSet}"
  | .CanInterface => return s!"{← v.CanInterface}"
  | .Interface => return RVal.show (← v.Interface)
  | .IsNil => return s!"{← v.IsNil}"
  | .Elem => return Value.show (← v.Elem)
  | .NumField => return s!"{← v.NumField}"
  | .typeField i => do
    let f ← v.typeField i
    return s!"{f.name} {f.exported} {f.embedded} {f.tag} {kindText f.ty.kind}"
  | .Field i => return Value.show (← v.Field i)
  | .Len => return s!"{← v.Len}"
  | .Index i => return Value.show (← v.Index i)
  | .Bool => return s!"{← v.getBool}"
  | .Int => return s!"{(← v.getInt).toInt}"
  | .Uint => return s!"{(← v.getUint).toNat}"
  | .String => return hex (← v.getString)
  | .OverflowInt i => return s!"{← v.OverflowInt i}"
  | .OverflowUint u => return s!"{← v.OverflowUint u}"
  | .IsZero => return s!"{← v.IsZero}"
  | .SetBool b => do v.SetBool b; return "ok"
  | .SetString s => do v.SetString s; return "ok"
  | .SetInt i => do v.SetInt i; return "ok"
  | .SetUint u => do v.SetUint u; return "ok"
  | .SetZero => do v.SetZero; return "ok"
  | .SetNew => do v.SetNew; return "ok"
  | .SetMakeSlice n => do v.SetMakeSlice n; return "ok"
  | .SetBytesOf s => do v.SetBytesOf s; return "ok"
  | .Set => do v.Set x; return "ok"

def writes : Op → Bool
  | .SetBool _ | .SetString _ | .SetInt _ | .SetUint _ | .SetZero | .SetNew | .SetMakeSlice _
  | .SetBytesOf _ | .Set => true
  | _ => false

/-- Goes from the root to a place: `f` `i` is `Field(i)`, `x` `i` is `Index(i)`, `e` is `Elem`. -/
partial def walk (v : Value) : Toks → M Value
  | "f" :: i :: r => do walk (← v.Field i.toInt!) r
  | "x" :: i :: r => do walk (← v.Index i.toInt!) r
  | "e" :: r => do walk (← v.Elem) r
  | _ => pure v

def split (ws : Toks) : List Toks :=
  ws.foldr (fun w acc => if w == "|" then [] :: acc else
    match acc with | a :: as => (w :: a) :: as | [] => [[w]]) [[]]

/-- What an operation gives, and the value after it if it writes. -/
def report (act : M String) (op : Op) (root : RVal) : String :=
  match act.run { root, next := 1 } with
  | .ok (s, st) => if writes op && s == "ok" then "ok " ++ RVal.show st.root else s
  | .error (.panic _) => "panic"
  | .error .pastLen => "old memory"
  | .error _ => "error"

/-- An operation that is not in the list runs too: it must stop with `pastLen`, or do what Go does. -/
def permitted (op : Op) (v x : Value) (act : M String) : M String := fun st =>
  match act st with
  | .error .pastLen =>
    if permits op (v.map (·.ty)) (x.map (·.ty)) then .error .pastLen else .ok ("not in the model", st)
  | r => r

/-- One line: the path of `v`, `|`, the path of `x`, `|`, and one operation, on `v` with `x` as the
argument of `Set`, or two: the first on `v`, and then the second on `x`, which is older than the first.
With `| twice`, the first one runs also before `v` and `x` are taken.
Each line starts from the value of the last `V` line. -/
def step (t : RTy) (root : RVal) (ws : Toks) : String :=
  match split ws with
  | p :: q :: os =>
    let twice := os.getLast? == some ["twice"]
    match (if twice then os.dropLast else os).mapM parseOp with
    | some [op] => report (do
        let v ← walk (valueOf t) p
        let x ← walk (valueOf t) q
        permitted op v x (run v x op)) op root
    | some [op, op'] => report (do
        if twice then
          let v ← walk (valueOf t) p
          let _ ← permitted op v v (run v v op)
        let v ← walk (valueOf t) p
        let x ← walk (valueOf t) q
        permitted op v v (permitted op' x v (do
          let _ ← run v v op
          run x v op'))) op' root
    | _ => "bad operation"
  | _ => "bad line"

end spike.reflect.diff

open spike.reflect.diff in
def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  let mut t : RTy := default
  let mut root : RVal := default
  for line in ← IO.FS.lines args[0]! do
    match (line.splitOn " ").filter (· ≠ "") with
    | "T" :: ws => match parseTy ws with
      | some (t', []) => t := t'
      | _ => throw (.userError s!"bad type {line}")
    | "V" :: ws => match parseVal ws with
      | some (v, []) => root := v
      | _ => throw (.userError s!"bad value {line}")
    | ws => out.putStrLn (step t root ws)
