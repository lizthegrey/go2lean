# A `reflect.Value` that can write

The test of the model of a `reflect.Value` that can write ([#1910](https://github.com/kitproj/go2lean/issues/1910)).

- The model is [lean/Go2Lean/ReflectTree.lean](../../lean/Go2Lean/ReflectTree.lean), with the list of the operations (`permits`). go2lean uses a part of it: see [docs/subset.md](../../docs/subset.md#writing-the-value-of-the-caller).
- [diff_test.go](diff_test.go) and [reflect_diff.lean](reflect_diff.lean) run each operation in Go and in the model, and compare the two.

## What the model assumes

**The value of the caller is a tree: no two ways lead to the same memory.**
A `Value` is a path in that tree. With a pointer in two fields, a write through one of them changes both in Go, and only one in the model.
A theorem that uses this model must say so.

**Two types of the model are the same exactly if they are the same in Go.**
The model compares them by name and form. So a translator must give each named type a name of its own: two functions can each have a local type `T`.

**A `Value` that is older than a write is no assumption: the model checks it.**
After `e := f.Elem()` and `f.Set(reflect.New(…))`, `e` still means the old memory in Go, which is not in the tree any more.
Each pointer and each slice has a number, and new memory has a new one. An operation that goes through an old number stops with `GoError.pastLen`.
No contract permits that error, so a proof has to show that it does not happen.

## The list

An operation that is not in this list is outside the model. It stops with `GoError.pastLen`, which no contract permits, or panics where Go panics. The test runs these too.
"Panics" means that Go panics for that kind, and the model does too.

| Operation | In the model for |
|---|---|
| `Kind`, `IsValid`, `CanAddr`, `CanSet`, `CanInterface` | each kind |
| `NumField`, `Field(i)`, `Type().Field(i)` (the name, the tag, exported, embedded) | structs. Each other kind panics |
| `Elem` | pointers. Not interfaces |
| `Index(i)` | slices and arrays. Not strings |
| `Len` | strings, slices, arrays, and pointers to arrays. Not maps and channels |
| `IsNil` | pointers and slices. Not maps, interfaces, channels and functions |
| `Bool`, `Int`, `Uint` | their kinds. Each other kind panics |
| `String` | strings. For each other kind it gives the name of the type, which the model does not have |
| `Interface` | a flat type: no pointer, slice, map, function, channel or interface in it, and no float. The result is a copy |
| `IsZero` | each type with no float, map, interface, channel or function in it |
| `OverflowInt`, `OverflowUint` | their kinds. Each other kind panics |
| `SetBool`, `SetString`, `SetInt`, `SetUint` | their kinds. Each other kind panics |
| `SetZero()`, `Set(reflect.Zero(v.Type()))` | each kind |
| `Set(reflect.New(v.Type().Elem()))` | pointers to a type of which the model has the values |
| `Set(reflect.MakeSlice(v.Type(), n, n))` | slices of such a type |
| `Set(reflect.ValueOf([]byte(s)))` | `[]byte`, and a named type of it |
| `Set(x)`, for an `x` that is a place of the same tree | two values of one flat type |

Some that are not in it: `Addr`, `Convert`, `Call`, `Method`, `Bytes`, `Slice`, `SetLen`, `SetMapIndex`, `reflect.Append`, `reflect.Copy`, `Pointer`.
`envconfig` needs `Addr().Interface()` for its own call of itself, and to look for the methods of a type. That is not solved here.

## The two read-only flags

Go has two flags for a value that it got through a field that is not exported. The difference decides what can be written:

- A hidden field that is not embedded makes all below it read-only.
- A hidden field that **is** embedded is read-only, but its exported fields can be set. `Field` drops this flag, and `Elem` keeps it.
- `Index` turns the second flag into the first. So the elements of a slice that is read-only in either way stay read-only, with all below them.

## What the test covers

Each operation, with some arguments each, on each place of a value of 44 types: each kind, named types, and some structs and arrays.
Each type is below an exported, a hidden and two embedded fields, and one more level of these, and also behind pointers, in slices and in an array.
Each is tested for a pointer to the value and for a copy of it.
For a write, the test compares the whole tree after it.

`TestOldValue` takes a `Value`, writes a place above it or next to it, and then uses the `Value`.
It compares the addresses in Go: the model may only say that it does not know if the `Value` means other memory than its path does now.

What it does not cover:

- **The text of a panic.** It compares only that both panic.
- More than two writes in a row.
- `MakeSlice` with a length for which there is no memory. Go panics, and the model does not, as for `make` ([docs/trust.md](../../docs/trust.md)).
- A type that reaches itself. A type of the model is finite, so there is none.
- 32-bit platforms: `int`, `uint` and `uintptr` have 64 bits.
