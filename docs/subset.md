# The Go subset

go2lean translates the Go constructs in the first table. For any other construct it gives an error with the position, if the code is in scope. The position is the one in the Go file: go2lean ignores `//line` directives, which generated code can have (issue #1496). It never drops code that a proof depends on. The advice of the error depends on where the code comes from (issue #80):

- A construct of the language, or a function, a type or a variable of the standard library (or of another package that has no model): a newer go2lean can add it.
  The error tells you to upgrade go2lean, and then to add a 👍 to the open issue that adds the construct or model, or to open an issue.
  For a function, a type or a variable with no model, it also gives the workaround until then: use it only in a function with `//lean:trusted` and a contract that states what it returns.
- A function, a type or a variable of a package of another Go module: a newer go2lean does not translate it, so the error does not say to upgrade. It gives the options: use it only in a function with `//lean:trusted`, or copy the code into your module so that go2lean translates it. It links to issue #78, which lets the owner of a module ship Lean for it.
- A construct that you can change now (an embedded field, for example): the error gives the change, with the names of your code (`unsupported: embedded field Mutex of type sync.Mutex in struct cache`: give the field a name, `mutex sync.Mutex`, and write `c.mutex.Lock()` for `c.Lock()`).

**Scope.** In a package with `//lean:` contracts, the functions with a `//lean:` directive are the roots, and go2lean translates everything that they use: functions, methods, types and variables, and the methods of an interface that a call can reach.
An unsupported construct in that code is an error.
Code that nothing verified uses is not an error: if it translates, it is translated as before; if it does not, go2lean leaves it out without a message, and so it leaves out the code that uses it.
So you can add a contract to one function of a package that also has channels, function values in a slice or types that go2lean does not support yet.
A package with no contracts at all is strict: each unsupported construct is an error.
The exception is a package that another package of the program imports and that you did not name in the command: it is translated for what the importers reach, so one function with no model that nothing uses does not fail `gen` of the importer (issue #355; see the row on other packages of the program).
Named in the command (`go2lean gen ./b`), it is strict.

| Supported | Notes |
|---|---|
| `bool`, `int`, `int8` … `int64`, `uint`, `uint8` … `uint64` | `int` and `uint` are 64 bits. Overflow wraps, as in Go. |
| `+ - * / % & \| ^ &^ << >>`, comparisons, `&& \|\| !` | `/` and `%` panic on zero. A shift count is a constant less than the width, or a value of an integer type: a count of the width or more gives 0 (or -1 for `>>` of a negative value), and a negative count panics, as in Go. |
| Conversions between integer types | Modulo 2^n, as in Go. |
| Constants, `min`, `max`, `panic` | |
| Package-level variables that no function changes, with a value that has no call (lookup tables), and package-level variables that an `init` function gives a value | A Lean definition. An array also gets a lemma for its size. A value `strings.NewReplacer(…)` with an even number of arguments that have no call is a definition too (see "Strings" below). So is `regexp.MustCompile("…")` with a constant pattern, for a variable that is not exported and that nothing changes (see "Net/url and regexp" below). A variable that only `init` functions write is a table too: its value is the result of the `init` functions (see "Init functions" below). A variable with a `//go:embed` line is an error (issue #858). |
| `var _ I = (*T)(nil)`, and each other package-level declaration with only the name `_` whose value runs no code (nil, a constant, `T{}`, `&T{}`, `new(T)`, or a conversion of one) | Nothing: it asks the compiler if `T` implements `I`. So `I` can be an interface that has no model, such as one of another package. |
| Package-level variables that a function changes (counters, caches in package maps, tables that `init` fills and a function changes, the top of a list of `//lean:heap` nodes) | A field of the state `Mem` of the package, and the functions that use them run in `HeapM Mem`. See "Package-level variables that change" below. |
| `copy(dst, src)` of a slice, from a slice or a string (issue #449) | `Slice.copyInto` gives the count, `min(len(dst), len(src))`, and the new `dst`; the caller takes it back, as for a call that writes a slice (`copy(a[:], src)` of a local array, `copy(a[2:], src)`, a slice parameter, a field behind a pointer parameter). An array behind an owned pointer supports `copy(p[i:j], src)` and `copy(p.Array[i:j], src)`, with or without the bounds (issue #700). The bounds have no call. The source expression may use reads and conversions. It can be a part of a slice, `copy(dst[i:], src[j:])`. If the elements hold memory, they have a second name in `dst` after it, as for all of a slice, and a write through one of the two names is an error. `n += copy(dst, src)` adds the count to a variable, and the count can be in a larger expression, as `n += uint(copy(dst, src))`: see "In-out calls in an expression". The pointer must be a parameter or a local that owns fresh storage. The checks reject package storage and array views that could observe a write through the pointer. The source is a value, so an overlap (`copy(xs[1:], xs)`) gives what `memmove` gives. `copy` follows the rules of a call that writes a slice: the same slice twice (`copy(x, x)`), a destination with a second name, a source that is a part of a package-level variable or of an array, a destination in a package variable, in a struct value or in a map, are errors. The count is the only result. See `examples/copies`. |
| `p[i]` for a pointer to an array | The same as `(*p)[i]`, as in Go: a read, an assignment and `p[i]++`, also in a contract. A nil pointer panics (issue #959). In a contract, the size of the array is `len(*p)`; `len(p)` is a constant in Go, so it is an error there (issue #1213). Go makes `len(*p)` a constant too, also for a nil `p`, so the contract has both: the size of the array in the model and Go's constant (issue #1262). The model has size 0 for a nil `p`, so `//lean:requires len(*p) == 4` also requires that `p` is not nil. In the `ensures` of a `//lean:trusted` function, `len(*p)` is the constant if `p` is nil. If `p` is not nil, the contract also requires that `*p` has its size (issue #1263). |
| `len(p[:])` for a pointer to an array | The model dereferences `p` once. A nil pointer panics. The other views of an array behind a pointer are in the rows for `copy` and for `f(x, p[:])`. |
| `f(x, p[:])` for a pointer to an array | All of the array is an argument of a function of the program, which writes it or only reads it, and the caller takes the new elements back. The pointer owns the array: it is a parameter, or a local from `new(T)` or `&T{}`. The elements hold no memory. The function does not keep the slice or give it back, no other argument has the array, and the call is not in a `defer`, a `go` statement or a function literal. |
| `f(x, p[i:j])` and `f(x, p.a[i:j])` for an array behind a pointer | In a function that writes a slice or an array, a call can read a part of the array at once, with the same rules for the pointer, the elements and the call. The function only reads the part: a function that writes a part gets an error. It is a function of the program that does not keep the part, or a function of the library that writes no argument and gives back only values of basic types, such as `binary.LittleEndian.Uint32(p[4:])`. The call writes nothing else that `p` reaches. `len(p[i:j])`, `p[i:j][k]`, `string(p[i:j])` and the source of a `copy` or an `append` follow the same rules. |
| Slice expressions `s[lo:hi]` on strings, and `a[lo:hi]` on slices that only read | A copy in the model. An omitted upper bound uses the length of the already evaluated base. On a slice it is permitted only in a function that writes no slice and does not return the slice expression, so no write can be seen through it. In a function that writes other memory, `a = a[i:j]` is permitted for a parameter `a` that it only reads (issue #1201): the elements hold no memory, and the function does not store `a`, give it back, give it a second name or use it in a function literal. The caller keeps its own slice. `hi` must not be more than `len(a)`. Go allows `hi` up to `cap(a)`, and the model has no capacity, so it stops there with an error that is not a panic (`GoError.pastLen`). It is a panic only if `a` has no room past its length (see the row of 3-index slices). No contract permits the error, so each other proof shows that `hi` is at most `len(a)`, also in a function with `//lean:may_panic`, `//lean:on_panic` or a deferred `recover` (issue #400), and in one that calls a function with such a slice expression (issue #407). An array has no other capacity, but the model asks for the same proof. In these functions, a slice expression on a slice whose upper bound is not `len(a)`, `0` or absent is an error inside a function literal or a `go` statement. So is a use of a function that has one, also in another package of the program, other than a direct call of the function or the method: as a value, through an interface, or as a method that `sort.Sort` or `fmt` calls. The model can lose the error there. |
| `string(p)` and `[]byte(s)` for `p []byte` | Copies, as in Go. |
| 3-index slices `a[lo:hi:max]` | The value is `a[lo:hi]`. `s = s[:len(s):len(s)]` for a parameter `s` changes nothing in the model, so a function that writes `s` can have it. A proof shows that `max` is at most `len(a)`, as for the upper bound of the slice expressions above. After that statement, `s` has no room past its length ([Recover](#recover)). |
| Append functions: a function that returns `append(p, …)` or `append(p, b...)` on its slice parameter `p` (or `p`, or the result of another append function on `p`), or that appends to `p` with `p = append(p, …)` before it returns `p` (issue #121) | The caller must assign the result to the same variable, `v = F(v, …)`, or return it from an append function for the same parameter. Then the old slice has no other name, so the memory that Go shares cannot be seen. |
| Generic functions whose constraints are unions of types, such as `[T string \| []byte]` | Translated once for each combination of the types (`F_string`, `F_slice_byte`). A call uses the instance of its type arguments, also in a `defer`. A function with a generic struct of its own type parameter in the signature is translated once: see "Generic functions, types and methods" below. |
| `uintptr` | 64 bits, as on the platforms of the releases. |
| Loop conditions with calls or slice expressions | The condition is evaluated at the start of each iteration in the model; the invariant does not repeat it. |
| Structs (values), struct literals, field assignment | |
| An embedded struct of the package with no methods (`type T struct { S }`), and its promoted fields, also in a contract | A field with the name of its type: `x.f` is `x.S.f` in the model. An embedded struct with methods (they are methods of `T` too), an embedded type of another package, and `unsafe.Offsetof` of a promoted field are errors. So is a field or a method that another package promotes from an embedded field that is not exported. |
| An embedded `error` (`type T struct { error }`) and an embedded pointer to a type of the package (`type T struct { *S }`), and their promoted fields and methods (issue #1630) | A field with the name of its type, and a method of `T` for each promoted one: `func (x T) Error() string { return x.error.Error() }`. Go panics if the embedded value is nil and the method needs it, so the method of `T` has the contract `//lean:requires x.error != nil`. That is a condition on `Error`, so the type has the limits of "Error types of the package" below. These are errors: a type that another one has as its definition (`type U T`), a generic `T`, an embedded type that can hold a `T`, a method of `S` with a contract other than `//lean:ensures` and `//lean:requires s != nil`, and a package that declares its own `error`, `nil` or `string`. |
| Slices and arrays: `len`, `a[i]`, `a[i] = v`, `make`, `make([]T, n, c)`, literals, `a = append(a, …)`, `a = append(a, b...)` | A slice is a value in the model; see "Shared memory" below. The model has no capacity: `make([]T, n, c)` panics if `n` is negative or `c` is less than `n`, as Go does, and then ignores `c`. |
| Named types that are not structs: `type ID string`, `type Kind uint8`, `type IDs []string`, `type M map[string]int`, `type Grid [3]int`, `type Op func(int) int`, generic ones of a slice, a map or a function (`type List[T any] []T`), their methods (value and pointer receivers), conversions, and constants (`iota`) | See "Named types" below. |
| Maps: `make` (with a size hint, constant or not: Go evaluates it and ignores its value, also a negative one), literals, `m[k]`, `v, ok := m[k]`, `m[k] = v`, `m[k]++`, `delete`, `len`, `m == nil`, `range` | A map is a value in the model, as a slice is. A write to a nil map panics, as in Go. See "Maps" below. |
| Strings: literals, `len(s)`, `s[i]` (a byte), `==`, `<` and the other comparisons, `range` over the runes, `+` | See "Strings" below. |
| `error` values: `nil`, `errors.New`, `fmt.Errorf` (also with `%w`), `err == nil`, `err != nil`, `err == ErrX` for a sentinel or a value of a string error type, `err.Error()`, `errors.Is`, `errors.As`, `errors.Unwrap`, `errors.Join`, error types of the package | Lean models with proved specs (`lean/Go2Lean/Errors.lean`). See "Errors" below. |
| `if`, `switch` (with and without a tag, with calls in the cases), `for` with `//lean:decreases` (not necessary for a [counting loop](#loops)), `range` over slices, arrays, integers, maps and strings (also the result of a call), `break` and `continue` (also with a label), `goto`, `return` | In a `switch`, a `break` only at the end of a case, also at the end of an `if` that ends the case. No `fallthrough`. See "Labels and goto" below for the labels that are errors. `range` over a function (`iter.Seq`) only for the iterators of the standard library listed under "Range over a function" below. See "Switch" and "Loops" below. |
| Functions, multiple and named results, methods with value and pointer receivers, recursion with `//lean:decreases` | A recursive function needs a measure in its doc comment, and some recursion is an error: see "Recursion". |
| Variadic functions, methods, function literals and function types (`func f(xs ...T)`), and their calls: `f(a, b)`, `f()` and `f(s...)` | The `...` parameter is a slice. See "Variadic functions" below. |
| Pointers to values of the package: `&T{…}` (also with the type left out, `[]*T{{k: 1}}`), `new(T)`, `nil`, `*p`, `p.f`, `p == nil`, `p != nil`, writes through pointers | See "Pointers" below. `new(x)` of a value (Go 1.26) is an error, in sequential and concurrent code: use `v := x` and `&v`, or `&T{…}`. |
| Generic functions, types and methods with the constraints `any`, `comparable` and `cmp.Ordered` (also a constraint of your own that lists the same types) | Lean implicit type parameters with `Inhabited` (and `DecidableEq`; for `cmp.Ordered` also `GoOrdered`, the order of Go). A `comparable` or `cmp.Ordered` type parameter that gets a float or an interface in the package, also in code that is left out of the model, is an error (issue #1778). A contract can use `==` only where Go can, and `<` on a `cmp.Ordered` type parameter. A `cmp.Ordered` type argument must be an integer type or `string`; a type argument with a float is an error. A type argument that is a fixed array (`[2]byte`, a named array, or an array of arrays) is an error too: the generic code takes the zero value of `T` (`var z T`, `make([]T, n)`, a missing key of a map) from `Inhabited T`, whose `default` for a Lean slice has no element (issue #388). A struct with an array field is fine: its `Inhabited` instance is the zero value `{}`. A union of integer types, `[T uint16 \| int32]`, is a constraint of a generic struct too: the struct, its methods and the functions that have one in the signature are translated once, with `[DecidableEq T] [GoInteger T]`. In them, a value of `T` can be moved, compared with `==`, converted (`int(x)`, `T(i)`) and used as an index, and a constant can be a `T`. Arithmetic, `<`, `min` and a call of a function that is translated once for each type are errors. In a contract, a `T` is its integer, `GoInteger.toGoInt x`. A proof does not know its range: `Go2Lean.toInt_conv` gives the value of `int(x)` from a bound in the contract. For code that depends on `T`, see "Type switches on a type parameter" below. |
| Interfaces of the package, method calls on them, type switches, type assertions, `== nil` | A closed sum type: the struct types of the package that implement the interface (value receivers), or nil. The interface is an error if code of the package that is left out of the model (or a `//lean:trusted` body, for a function that it calls) gives it another value: a pointer, a slice, or `x.(I)` of an `any` (issue #1768). An interface that embeds others (`interface { Reader; Closer }`) has the methods of all of them, a call dispatches on the interface of the value, and a value of such an interface is a `Reader` (`var r Reader = rc`) by a match on its cases (issue #342). An interface that no struct implements has the case `nil` only (issue #339). A function that calls a method through the interface is left out if the package leaves out that method of one of the structs (issue #1879). A value with no case (a pointer, a generic struct, a named type that is not a struct, a value of another package) is an error where the code converts it to the interface. go2lean does not see that conversion in the body of a `//lean:trusted` function, so such a function cannot give an interface of the package or an `any` to the translated code (issue #867): see `//lean:trusted` below. A value given as an interface of another package is an error too. A call of a method of an interface of another package (`dep.New().M()`) needs a function in that package that calls the method through the same interface; else it is an error (issue #1856). |
| `nil` for a pointer, a map, a slice, an error, a function value, an interface of the package and `any`; `== nil` and `!= nil` on a pointer, a map, an error, a function value, an interface of the package and `any`, and on a slice (exact where the code shows what an empty one is, else an input) | See "Nil" below. |
| `struct{}` and `struct{}{}`, also in `map[K]struct{}`, `[]struct{}` and `chan struct{}` (in `//lean:system`) | `Unit`, which has one value. A `struct{}` as an `any` (and so an argument of `fmt`), and an array of them in `==`, are errors, as is each other struct type with no name (issue #928). |
| Values of type `any` (basic types, structs and named types of the package, errors), `x.(T)`, `v, ok := x.(T)` and `switch v := x.(type)` on `any` and on `error`, and on `any` to an interface (`x.(Shape)`, `_, ok := x.(fmt.Stringer)`) | See "Any and type assertions" below. |
| Calls and struct types of other packages of the program (the packages of the Go module, and import paths with a domain) | Translate each package (`go2lean check ./...`). The model of a package imports the model of the other package (`<dir>/<pkg>_gen.lean`), and the names are in its namespace, from its path in the module (`examples.numbers.Gcd`). The proofs import its proofs and use its contracts. Two packages with one name in different directories are two namespaces. `gen`, `check` and `refute` of one package also translate the packages of the module that its model imports, so lake can build it. The model of a package leaves out the declarations that do not translate and that nothing verified in it uses (see "Scope"), and so does a package with no contracts that another package imports. A package with no contracts that you name in the command is strict. A use of such a type or function in another package is an error at the use, with the reason (issue #146). A struct with one field that does not translate is left out with all its methods, also the methods that do not use that field. A package-level variable that another package of the module writes (by its name: an assignment, `++`, `&a.V`, a method call on it, or any use of a variable that holds a slice, a map, a pointer, a channel or an interface) is not a constant of the model of its package, and a use of it is an error with the place of the write (issue #721; the check reads the files of the module that import the package, and a package of another module is an assumption, see docs/trust.md). A package-level variable of another package of the module is the constant of the model of that package if no package of the module changes it (issue #146): a sentinel error keeps its identity, so `errors.Is(err, a.ErrX)`, `err == a.ErrX` and `return a.ErrX` work across packages, also in a contract. A variable that a function of its package changes (issue #134), or that another package writes (issue #721), is an error at the use, with the reason. `go_verify` unfolds a constant variable of a basic type (`a.Limit`, `a.Name`), and of a struct with only fields of basic types, as it does in the package itself. It does not if the strings in the value are not constants or have more than 100 bytes together. A contract that depends on the value of such a variable, or of an array, needs a proof by hand. A dot import of a package (`import . "example.com/m/a"`) is not supported for its variables ("unsupported: the name ErrX"), and a variable whose value is a function that changes the state of its package (`var Hook = Inc`) does not build (issue #781). An instance of a generic struct of another package of the module (`util.Pair[int, int]`) is translated as one of the package; a method of a generic type of another package with a pointer receiver and no contract has the default contract (no panic), which a nil receiver breaks, so give it a contract. A package of another Go module is not translated (issue #78): each use of it is an error that says to use it only in a function with `//lean:trusted`, or to copy the code into the module. |
| `sort.Ints` | A Lean model with a proved spec (`lean/Go2Lean/Std.lean`). |
| Function literals and function values: `func(x int) int { … }`, a variable or parameter of a function type, a call of it, a named function used as a value, a function that returns a function, a field of a function type, an element of a slice, an array or a map of a function type (`[]func(int) int`, `map[string]func(int) int`, and a call `fs[i](x)` or `ops[name](x)`) a method value with a value receiver, and a function of `unicode` of one rune (`strings.TrimRightFunc(s, unicode.IsSpace)`) | A Lean function that can panic (`A → GoM B`). A function literal uses the variables around it by their value, so go2lean rejects the code where Go and the model can differ. See "Function values" below. |
| `sort.Slice`, `sort.SliceStable`, `slices.SortFunc`, `slices.SortStableFunc`, `sort.Search`, `slices.IndexFunc`, `slices.ContainsFunc`, `slices.DeleteFunc` | Lean models with proved specs (`lean/Go2Lean/Funcs.lean`). See "Function values" below. |
| `slices.MaxFunc`, `slices.MinFunc`, `slices.IsSortedFunc`, `slices.EqualFunc`, `slices.CompareFunc`, `slices.CompactFunc`, `slices.BinarySearchFunc`, `sort.SliceIsSorted`, `sort.Find` | Lean models with proved specs (`lean/Go2Lean/SlicesFunc.lean`). See "Function values" below. |
| `maps.Equal`, `maps.EqualFunc`, `maps.DeleteFunc` | Lean models with proved specs (`lean/Go2Lean/MapsFunc.lean`). `maps.DeleteFunc` writes its map argument: the argument is in-out. `EqualFunc` and `DeleteFunc` call the function in the order of `range`, which a proof does not know. |
| `slices.Collect(g(x))`, `slices.Sorted(g(x))`, `slices.SortedFunc(g(x), cmp)` and `slices.SortedStableFunc(g(x), cmp)` for `g` one of `maps.Keys`, `maps.Values` and `slices.Values` | Lean models with proved specs (`lean/Go2Lean/MapsSeq.lean`): the keys or values in the order of `range` (`GoMap.orderAt`, which a proof does not know and which is new for each call, so `Collect`, `SortedFunc` and `SortedStableFunc` of a map are inputs, and `Sorted` is not, issue #1578; its spec says that the keys are the keys of the map, each once), sorted for `slices.Sorted`, and sorted by `cmp` for `SortedFunc` and `SortedStableFunc`, as `slices.SortFunc` (of the keys or values of a map, the order of the map is not known, so `SortedStableFunc` does not say the order of equal elements either). go2lean has no model of `iter.Seq`, so the sequence must be the call `g(x)` itself: `seq := maps.Keys(m)` and a sequence of another function are errors. So are `Collect`, `SortedFunc` and `SortedStableFunc` of elements that have a slice, a map, a pointer or an interface: the new slice shares their memory (issue #1003), as for `slices.Clone`. |
| `sort.Sort(T(x))`, `sort.Stable(T(x))` and `sort.IsSorted(T(x))` for a named slice type `T` of the package with `Len`, `Less` and `Swap` in the standard form, for `sort.IntSlice` and `sort.StringSlice`, and for `sort.Reverse(T(x))` | The model of `sort.Slice` (or `sort.SliceIsSorted`) with the `Less` method as the less function, `<` for `IntSlice` and `StringSlice`, and the arguments swapped for `Reverse`. The type and its three methods are also translated, as for any named type. See "Function values" below. |
| `strings.IndexFunc`, `strings.LastIndexFunc`, `strings.TrimFunc`, `strings.TrimLeftFunc`, `strings.TrimRightFunc`, `strings.Map`, `strings.FieldsFunc` | Lean models with proved specs (`lean/Go2Lean/StringsFunc.lean`), over the runes of the string. See "Function values" below. |
| `sort.Strings`, `slices.Sort`, `slices.Contains`, `slices.Index`, `slices.Equal`, `slices.Clone`, `slices.Reverse`, `slices.Insert`, `slices.Delete`, `maps.Clone`, `maps.Copy`, `cmp.Compare`, `cmp.Or` | Lean models with proved specs (`lean/Go2Lean/Slices.lean`). The element type of `slices.Sort` and the type of `cmp.Compare` must be an integer type or `string`. See "Shared memory" below. |
| `slices.Max`, `slices.Min`, `slices.IsSorted`, `slices.BinarySearch`, `slices.Compare`, `slices.Compact`, `slices.Concat`, `slices.Repeat`, `sort.IntsAreSorted`, `sort.StringsAreSorted`, `sort.SearchInts`, `sort.SearchStrings` | Lean models with proved specs (`lean/Go2Lean/SlicesOrd.lean`), on the ordered types of `GoOrdered` (no floats). `BinarySearch` and the `Search…` functions are Go's loop, so they give Go's index also for a slice that is not sorted; their specs give the order facts for a sorted slice. `Max` and `Min` panic for an empty slice. `Compact` is an append function, as `slices.Delete`. |
| `slices.Replace`, `slices.Grow`, `slices.Clip`, `cmp.Less` | Lean models with proved specs (`lean/Go2Lean/SlicesOrd.lean`). `Replace` and `Grow` are append functions, as `slices.Insert`: write `v = slices.Replace(v, i, j, xs...)`. The model has no capacity, so `Grow` and `Clip` give the same elements; `Grow` panics for a negative `n`. The result of `Clip` shares the memory of its argument, as a slice expression. `cmp.Less` is `<` on a type that is not a float. |
| `strings.Split`, `strings.HasPrefix`, `strings.HasSuffix`, `strings.Index`, `strings.Contains`, `strings.Cut`, `strings.TrimPrefix`, `strings.TrimSuffix`, `strings.TrimSpace`, `strings.Join`, `strings.ToLower`, `strconv.ParseUint`, `strconv.ParseInt`, `strconv.Atoi`, `strconv.Itoa` | Lean models with proved specs (`lean/Go2Lean/Strings.lean`). See "Strings" below. |
| `strings.Replace`, `strings.ReplaceAll`, `strings.SplitN`, `strings.EqualFold`, `strings.Fields`, `strings.ToValidUTF8`, `strings.Repeat`, `strings.LastIndex`, `strings.IndexByte`, `strings.Count`, `strings.ToUpper`, `strings.Trim`, `strings.TrimLeft`, `strings.TrimRight`, `strconv.FormatInt`, `strconv.FormatUint`, `strconv.ParseBool`, `strconv.FormatBool`, `strconv.Quote`; `[]rune(s)`, `string(runes)`, `string(r)` for a rune | Lean models with proved specs (`lean/Go2Lean/StringsMore.lean`). See "Strings" below. |
| `strings.NewReplacer` and the method `Replace` of `*strings.Replacer` | A Lean model with proved lemmas (`lean/Go2Lean/Replacer.lean`). See "Strings" below. |
| `html.EscapeString` | A Lean model with a proved spec (`lean/Go2Lean/Html.lean`). It replaces each original `&`, `'`, `<`, `>` and `"` byte with its Go entity in input order and preserves all other bytes, including invalid UTF-8. The escaped length must fit in a Go string. |
| `http.Handler`, `http.NotFoundHandler()`, `http.RedirectHandler(url, code)` | A handler that code keeps and never calls, as a router does when it chooses one (`examples/handlers`, issue #1906). It is nil, or a value that the model knows nothing about. Code can give it to a function, keep it in a field, a slice or the values of a map, and compare it with nil. The two functions give a handler that is not nil. An error: a call of `ServeHTTP`, a comparison of two handlers (also inside a struct, and in a contract), a type assertion or a type switch, a handler as an `any` or a map key, and any other value as an `http.Handler`, such as `http.HandlerFunc(f)` or a struct of the package. A `//lean:trusted` function that gets a handler can call it, so the model says nothing of the state of the package after the call. `run-diff` does not run a function with a handler in a parameter or a result. In a `//lean:system` program, a handler has the rules of that section. |
| `http.CanonicalHeaderKey` | Canonicalizes ASCII header keys and returns the original bytes if any byte is invalid in a header key. A private immutable package variable can use a call with a constant string argument as its initializer. |
| `strings.IndexRune`, `strings.ContainsRune`, `strings.IndexAny`, `strings.ContainsAny`, `strings.LastIndexAny`, `strings.LastIndexByte`, `strings.Compare`, `strings.Clone`, `strings.CutPrefix`, `strings.CutSuffix`, and the `bytes` functions of the same names that give an index or a `bool` | Lean models with proved bounds (`lean/Go2Lean/Runes.lean`): the runes as `range` decodes them, or from the end as `utf8.DecodeLastRuneInString` does, as in Go. |
| `strconv.AppendInt`, `strconv.AppendUint`, `strconv.AppendBool` | Lean models (`lean/Go2Lean/Runes.lean`): the `FormatInt`, `FormatUint` or `FormatBool` model, appended to `dst`. They are append functions, as `slices.Insert`: write `b = strconv.AppendInt(b, …)` on a local slice `b`. |
| `strconv.Unquote`, `strconv.UnquoteChar`, `strconv.CanBackquote` | Lean models with proved specs (`lean/Go2Lean/Unquote.lean`): Go's code byte by byte, with each escape. |
| `strconv.Quote`, `QuoteToASCII`, `QuoteToGraphic`, `QuoteRune`, `QuoteRuneToASCII`, `QuoteRuneToGraphic`, the `AppendQuote` forms, `QuotedPrefix`, `IsPrint`, `IsGraphic` | Lean models with proved specs (`lean/Go2Lean/Quote.lean`): Go's code byte by byte. The `Append` forms are append functions, as `strconv.AppendInt`. `IsPrint` and `IsGraphic` are the models of `unicode.IsPrint` and `unicode.IsGraphic`. |
| `strings.SplitAfter`, `strings.SplitAfterN`, `bytes.SplitAfter`, `bytes.SplitAfterN`, `bytes.Clone` | Lean models (`lean/Go2Lean/Runes.lean`): the parts of `Split` or `SplitN`, each but the last with the separator after it, as Go's `genSplit`. The results of the `bytes` functions other than `Clone` share memory with the argument. |
| `bufio.NewScanner(strings.NewReader(s))`, `bufio.NewScanner(bytes.NewReader(b))` and the methods `Scan`, `Text`, `Bytes` and `Err` of the `*bufio.Scanner`, and `bufio.ErrTooLong` | The default scanner of lines over a new reader (issue #546; `lean/Go2Lean/Scanner.lean`). The model knows the whole input, so the reader has to be made in the call of `NewScanner`: a `strings.NewReader`, or a `bytes.NewReader` of a new slice (`[]byte(s)`, a literal, `make`, a call that shares no memory). `os.Stdin`, a file, a named reader and an `io.Reader` parameter are errors. The Scanner is a local variable that is the only name of its pointer: no parameter, field, package variable, copy, argument, return, address or function literal that uses it. `Scan` is accepted as the condition of a `for` (`for sc.Scan() { … }`, the loop gets the measure of the unread input) or an `if`, as a statement, as the value of an assignment or as a return value, not inside `&&` or another expression. `Text` is a new string. `Bytes` is a view of the buffer that the next `Scan` can overwrite, so it is accepted only as `string(sc.Bytes())`, `len(sc.Bytes())`, `range sc.Bytes()` and `append(x, sc.Bytes()...)`. A line over 64 KiB gives `ErrTooLong` from `Err`, as in Go. `Buffer`, `Split` and the zero `Scanner` are errors. A loop that scans again after a `Scan` that gave false needs a measure that the library does not give yet: break on a false `Scan`. |
| `os.IsNotExist(err)` | Only where the model knows the error: `nil`, a sentinel (`os.ErrNotExist`, `fs.ErrNotExist`, an `errors.New` variable), the result of `errors.New`, `fmt.Errorf` (a wrapped error is not unwrapped, as in Go) or `errors.Join`, or a local variable that holds one and never changes. The error of a file (`os.Open`, `os.Stat`, `os.ReadFile`), of a parameter or of another function can be a `*fs.PathError`, a `*os.LinkError`, a `*os.SyscallError` or a `syscall.Errno`, which the model does not represent, so it is an error to ask (use `errors.Is(err, fs.ErrNotExist)`). |
| `bufio.ScanBytes`, `bufio.ScanLines`, `bufio.ScanRunes`, `bufio.ScanWords` | Direct calls to split functions. The token may share memory with the input, so the same restrictions as for `bytes.Cut` apply. `ScanBytes` and `ScanRunes` require nonempty input or EOF. `ScanRunes` waits for incomplete UTF-8 before EOF and consumes one byte per malformed encoding, returning U+FFFD. `ScanWords` skips leading Unicode whitespace and consumes one delimiter after a word. Before EOF it leaves an unterminated word in the buffer. |
| `bytes.Cut`, `bytes.CutPrefix`, `bytes.CutSuffix`, `bytes.SplitN`, `bytes.Replace`, `bytes.ReplaceAll`, `bytes.ToValidUTF8`, `bytes.Runes`, `bytes.IndexFunc`, `bytes.LastIndexFunc`, `bytes.ContainsFunc`, `bytes.TrimFunc`, `bytes.TrimLeftFunc`, `bytes.TrimRightFunc`, `bytes.FieldsFunc`, `bytes.Map`, `strings.ContainsFunc` | Lean models (`lean/Go2Lean/Runes.lean`): the `strings` model of the same name on the bytes, with its proved facts. The results of `Cut`, `CutPrefix`, `CutSuffix`, `SplitN` and the `Trim…Func` and `FieldsFunc` functions share memory with the argument, so the rules for `bytes.TrimSpace` below apply to them. |
| `bytes.Equal`, `bytes.Compare`, `bytes.HasPrefix`, `bytes.HasSuffix`, `bytes.Contains`, `bytes.Index`, `bytes.LastIndex`, `bytes.IndexByte`, `bytes.Count`, `bytes.TrimSpace`, `bytes.TrimPrefix`, `bytes.TrimSuffix`, `bytes.Trim`, `bytes.TrimLeft`, `bytes.TrimRight`, `bytes.Split`, `bytes.Fields`, `bytes.Join`, `bytes.Repeat`, `bytes.ToLower`, `bytes.ToUpper`, `bytes.EqualFold` | Lean models with proved specs (`lean/Go2Lean/Bytes.lean`): the models of `strings` on the bytes. See "Shared memory" below. |
| `fmt.Sprintln(args...)` | Fresh unknown text ending in a newline for a checked slice of arguments. |
| `fmt.Sprintf`, `fmt.Sprint` | The model knows the text of `%d`, `%v`, `%s`, `%t` and `%%` with integer, `string` and `bool` arguments; other texts are unknown. `fmt.Sprintf(format, args...)` has a new unknown text for each call. See "Errors" below. |
| `print`, `println` with numbers, strings and bools | The model evaluates the arguments, which can panic. The text goes to the standard error, which is not in the model. |
| `fmt.Print`, `fmt.Println`, `fmt.Printf`, `fmt.Fprint`, `fmt.Fprintln`, `fmt.Fprintf`, `log.Print`, `log.Println`, `log.Printf`, `w.Write(p)`, `io.Copy(w, r)`, `flag.Parse` | Output (`flag.Parse` can also exit: `//lean:may_panic`), as a statement (also `_, _ = …`). The model writes nothing and the proof does not depend on the text. `w.Write(p)`, `io.Copy(w, r)`, `fmt.Fprint`, `fmt.Fprintln` and `fmt.Fprintf` to an opaque writer have results and may panic (`//lean:may_panic`): see "Output is an effect" below. For the others the results (the count and the error) are not available. See "Input, output, exit and mutexes" below. |
| `os.Exit`, `log.Fatal`, `log.Fatalf`, `log.Fatalln` | The program ends (`GoError.exit`). The contract needs `//lean:may_panic`. |
| `os.Getenv`, `flag.String`, `flag.Int`, `flag.Bool`, `time.Now`, `os.Stdin`, `os.Stdout`, `os.Stderr` | Inputs that the model does not know (opaque values; `time.Now` has a new value at each call, see "The world of the inputs"). |
| `runtime.FuncForPC(pc)`, `f.Name()`, `f.FileLine(pc)` | A fresh optional handle with opaque metadata, for direct observations only. |
| `runtime.Callers(skip, pc)` | Writes an unknown prefix of return addresses to a writable slice and returns the number written. |
| `os.Open`, `os.Create`, `os.OpenFile`, `os.ReadFile`, `os.WriteFile`, `os.Stat` (`fi.Name()`, `fi.Size()`, `fi.IsDir()`, `fi.ModTime()` on a fresh local), `os.Chdir`, `os.Chmod` (with a constant mode), `os.Remove`, `os.RemoveAll`, `os.Mkdir`, `os.MkdirAll`, `os.MkdirTemp`, `os.Getwd`, `os.Getuid`, `os.Getgid`, `filepath.Glob`, `exec.LookPath`, `debug.Stack`, `f.Close()`, `f.Sync()`, `f.Read(p)`, `f.WriteString(s)`, `io.WriteString(w, s)`, `io.ReadAll(r)` | Files: the data and the errors are inputs that the model does not know (opaque), and what is written is not in the model. `f.Read(p)` gives `p` back with new bytes. See "Files, the environment, flags, loggers and sync.Once" below. |
| `os.Args`, `os.LookupEnv`, `syscall.Getenv`, `runtime.NumCPU`, `runtime.Version`, `os.Setenv`, `os.Unsetenv`, `os.Environ`, `flag.Args`, `flag.Arg`, `flag.NArg`, `flag.Duration`, `flag.StringVar`, `flag.IntVar`, `flag.BoolVar`, `flag.DurationVar` | The environment, the flags, the number of processors and the version of Go, as inputs (opaque values, the same for the whole run). A proof does not know that `runtime.NumCPU()` is positive. `flag.StringVar(&x, …)` and the others change the variable `x`. |
| `flag.NewFlagSet`, `FlagSet.IntVar`, `BoolVar`, `StringVar`, bounded `Var`, `Parse`, `FlagSet.Name`, `Parsed`, `NFlag`, `NArg`, `Arg`, `Args`, `Lookup` nil tests and metadata | A read-only snapshot, and the registration and `Parse` of a local `ContinueOnError` set in one idiom. See “Local flag sets” below. |
| `log.New`, `log.Default`, `log.SetFlags`, `log.SetPrefix`, `log.SetOutput`; the methods of a `*log.Logger`: `Print`, `Printf`, `Println`, `Fatal`, `Fatalf`, `Fatalln`, `Panic`, `Panicf`, `Panicln`, `SetFlags`, `SetPrefix`, `SetOutput`; `log.Panic`, `log.Panicf`, `log.Panicln` | Each output call of a logger is a fresh outcome in `GoIO`: the writer can panic in `Write`, even before `Fatal*` exits or `Panic*` panics, so the contract needs `//lean:may_panic` (issues #462, #606). The text is not in the model. |
| `once.Do(f)` of a `sync.Once` variable or field | `f` runs the first time. See below. |
| `sync.Mutex` and `sync.RWMutex`: `Lock`, `Unlock`, `RLock`, `RUnlock` (also with `defer`), as a field, a package-level variable, or a pointer; `io.Writer`, `io.Reader`, `*os.File` and `time.Time` as types | In code that is not `//lean:system`, a mutex has no state, and `Unlock` and `RUnlock` do nothing. A `Lock` or an `RLock` of a mutex in a struct that another goroutine can reach makes that struct unknown: see "Mutexes" below. `defer m.Unlock()` with a `*sync.Mutex` keeps the pointer, and panics only when the call runs if it is nil (issue #1862). |
| `sync/atomic`: `Load`, `Store`, `Add`, `Swap`, `CompareAndSwap` of `atomic.Int32`, `Int64`, `Uint32`, `Uint64` and `Bool`, and the functions of `sync/atomic` with `&x` (`atomic.AddInt64(&x, d)` and the like); `sync.Map`: `Load`, `Store`, `LoadOrStore`, `LoadAndDelete`, `Delete`; `sync.Pool`: `Get` and `Put` of a pointer to an array of numbers | In code that is not `//lean:system`, one goroutine: an atomic operation on a local variable is a plain operation; behind a pointer or in a slice, another goroutine can change the value, and the model does not know it, and a `Load` (or an `Add`, a `Swap`, a `CompareAndSwap`) makes the struct that holds the atomic unknown. See "Atomics and sync.Map" below. |
| `math/big.Int` through a `*big.Int`: `big.NewInt`, `Set`, `SetInt64`, `Abs`, `Add`, `Sub`, `Mul`, `Div`, `DivMod`, `Sign`, `Cmp`, `IsInt64`, `Int64`, `String`, and `%d` of a `*big.Int` in `fmt.Sprintf`; `unicode/utf16.DecodeRune` | `big.Int` is an owned integer of arbitrary size. See "Math/big" below. `utf16.DecodeRune` is exact on all pairs of runes, also for negative values and values outside the code space (`lean/Go2Lean/Utf16.lean`). |
| `net`: `net.ParseIP`, `net.ParseCIDR`, `net.IPv4Mask`, `IP.String`, `IP.To4`, `IPMask.String`, `(*IPNet).String`, the fields `IP` and `Mask` of an `*IPNet`, `len` and `ip[i]` of an `IP` | A `net.IP` and a `net.IPMask` are the bytes (`Slice UInt8`), and a nil and an empty one are the same value. The program only reads them: no composite literal, `make`, conversion (except `string(ip)`), slice expression, `copy` or `append` into one, write to an element or to a field of an `IPNet`, `&ip`, `*net.IP`, nor a `[]byte` that Go would share with one. `ip == nil` only for the result of `ParseIP` or `To4`, or a local variable that has only such values. The error of `ParseCIDR` is tested with `nil` or read with `Error()`: its identity is not observable. Not modelled: `Equal`, `Contains`, `Mask`, `IPv4`, `CIDRMask`, `fmt` of an `IP`. |
| `url.ParseQuery`, `URL.Query`, and `url.Values` (`make(url.Values)`, an empty literal, a parameter or a field) with `Get`, `Has`, `Encode`, `Set`, `Add` and `Del` | A GoMap of slices (`Std.urlValues…`). `Set`, `Add` and `Del` change the map, so the call is an in-out call of the variable (as a function that writes a map parameter is) and a copy that shares the map (`w := v`, `f(v, v)`) is rejected as for any map. Rejected, with the reason: `v[k]`, a range with the slices, `delete`, a literal with elements, a conversion from or to another map type, `*url.Values`. A nil `Values` has the nil map of Go: `Set` and `Add` panic. `ParseQuery` and `Query` are errors if the build names the `GODEBUG` setting `urlmaxqueryparams` or the module can change `GODEBUG` while it runs, and the result for 10000 `&` or more is not known (#903). |
| `reflect`: `reflect.ValueOf` and `reflect.TypeOf` of an operand of a known type or of `nil`, `Value.IsValid`, `Value.Kind`, `Value.Type`, `Type.Kind`, `Type.Elem`, `Type.Key`, `Type.Len`, `Type.Name`, `Type.String`, `Type.PkgPath`, `Kind.String`, the `Kind` constants, and `==` and `!=` of two `reflect.Type`s | Read-only metadata for supported scalars, unnamed composites and concrete named pointers. Closed `TypeOf` calls also admit named structs and composites with static interface components. See "Reflect" below. |
| `reflect.StructTag.Get`, `Lookup` | Direct calls on a `reflect.StructTag` string, with Go 1.24.11 byte scanning and unquoting. |
| `json.Number.Int64` and `json.Number.Float64` | Calls on direct values use `strconv.ParseInt(string(n), 10, 64)` and `strconv.ParseFloat(string(n), 64)` respectively, even on malformed JSON numbers. The float is opaque. Pointer receivers, promoted methods and method expressions are outside this model. |
| `encoding/json`: `json.Marshal` of a plain `string`, `map[string]string` or a value with a [supported `MarshalText` method](#json-text-marshaling), and `json.Unmarshal(data, &dst)` into a local `string`, `map[string]string` or `[]string` | The collection destination must be a new local variable with no prior uses, a zero or literal map or a zero or empty literal slice. Collection decode calls in loops and function literals are rejected. A decoded slice can only be indexed, ranged over or passed to `len`. Maps encode in byte order of the keys, with nil encoded as `null`. Malformed input and a top-level type mismatch preserve the destination. A valid object or array can update the destination even on an element type error. Unmarshal errors can be discarded or compared with `nil` ([#475](https://github.com/kitproj/go2lean/issues/475)). |
| `encoding/csv`: `csv.NewReader(strings.NewReader(s)).Read()` (also through a variable of a new `strings.Reader` and one of the `csv.Reader`, with no other use), and `w := csv.NewWriter(b)` with `w.Write(record)` and `w.Flush()` on a `bytes.Buffer` that the function makes empty | Only these two idioms. The reader gives the first record of its input, with default settings; the error is compared with `nil` or `io.EOF` and nothing else (its text is a placeholder: not returned, not printed, not wrapped), and `Read` runs once, not in a loop. The writer gives the bytes of each record to the buffer at `Write`, and the buffer is read only after `Flush`, a statement of the block of `csv.NewWriter`; the error of `Write` is nil. Rejected, with the reason: `Comma`, `UseCRLF` and the other fields, `ReadAll`, `Error`, `WriteAll`, a second `Read` or `Flush`, another reader or writer, a reader or buffer with another use. |
| `net/url`: `url.Parse`, `URL.String`, `Redacted`, `ResolveReference`, `JoinPath`, `Hostname`, `Port`, `EscapedPath`, `IsAbs`, the fields of `url.URL`, `*url.Userinfo` (`url.User`, `url.UserPassword`, `Username`, `Password`, `String`), `url.QueryEscape`, `PathEscape`, `QueryUnescape`, `PathUnescape` | A port of the algorithms of Go 1.24 to 1.28; another version is an error (#903). See "Net/url and regexp" below. |
| `net/netip`: `ParseAddr`, `MustParsePrefix`, `Addr.IsValid`, `Addr.Unmap`, `Addr.WithZone`, `Addr.String`, `Prefix.Contains` | Immutable `Addr` and `Prefix` values, including their zero values. The model preserves IPv4 versus IPv4-mapped IPv6, zones and prefix address bits. The `ParseAddr` error is observable only through a nil comparison in Go code. The model records whether `MustParsePrefix` panics and uses a fixed panic message. |
| `regexp`: `Compile`, `MustCompile`, `MatchString`, `QuoteMeta`, and the methods `Match` (on `[]byte`), `MatchString`, `FindString`, `FindIndex`, `FindStringIndex`, `FindStringSubmatch`, `FindSubmatchIndex`, `FindStringSubmatchIndex`, `FindAllString`, `FindAllStringSubmatch`, `FindAllIndex`, `FindAllStringIndex`, `FindAllSubmatchIndex`, `FindAllStringSubmatchIndex`, `Find`, `FindAll`, `FindSubmatch` and `FindAllSubmatch` on `[]byte` (results are only read), `Longest` (on a local variable), `Split`, `ReplaceAll`, `ReplaceAllString`, `ReplaceAllLiteral`, `ReplaceAllLiteralString`, `ReplaceAllStringFunc` (a function literal or a function of the program; it cannot write a captured variable, and the spec needs it to return), `NumSubexp`, `String` of `*regexp.Regexp` | A backtracking matcher for the syntax of Perl that Go has. See "Net/url and regexp" below. |
| `strings.Builder` and `bytes.Buffer`: `WriteString`, `WriteByte`, `WriteRune`, `Write`, `Reset`, `Grow`, `String`, `Len`, `Bytes` (buffer only), `bytes.NewBufferString`, and `fmt.Fprint`, `Fprintln`, `Fprintf` with one as the writer; the read methods of `bytes.Buffer` (`Read`, `ReadByte`, `ReadRune`, `ReadBytes`, `ReadString`, `Next`, `Truncate`, `WriteTo`, `UnreadByte`, `UnreadRune`), `bytes.NewBuffer`, `io.ReadAll` and `io.Copy` on a buffer; `strings.NewReader`, `bytes.NewReader` and the methods `Read`, `ReadByte`, `ReadRune`, `UnreadByte`, `UnreadRune`, `Seek`, `ReadAt`, `WriteTo`, `Reset`, `Len`, `Size` of `*strings.Reader` and `*bytes.Reader` | See "Strings.Builder and bytes.Buffer" and "Readers" below. |
| `float64` and `float32`: `+ - * /`, `==`, `!=`, `<`, `<=`, `>`, `>=`, constants, conversions to and from integers and between the two, `math.Abs`, `Floor`, `Ceil`, `Sqrt`, `Trunc`, `Round`, `Mod`, `Max`, `Min`, `Pow`, `Exp`, `Log`, `Log2`, `Log10`, `Sin`, `Cos`, `Cbrt`, `Hypot`, `Tan`, `Asin`, `Acos`, `Atan`, `Atan2`, `Sinh`, `Cosh`, `Tanh`, `Exp2`, `Expm1`, `Log1p`, `Signbit`, `Copysign`, `Frexp`, `Ldexp`, `Modf`, `Nextafter`, `Dim`, `Logb`, `Ilogb`, `Remainder`, `FMA`, `Erf`, `Erfc`, `Gamma`, `Pow10`, `RoundToEven`, `Nextafter32`, `Asinh`, `Acosh`, `Atanh`, `Sincos`, `Lgamma`, `Erfinv`, `Erfcinv`, `J0`, `J1`, `Jn`, `Y0`, `Y1`, `Yn`, `Float64bits`, `Float64frombits`, `Float32bits`, `Float32frombits`, `IsNaN`, `IsInf`, `Inf`, `NaN`, the constants of `math` (`math.MaxInt64`, `math.Pi` and the others), `strconv.FormatFloat`, `strconv.ParseFloat` | Lean `Float` and `Float32`. Contracts cannot compare floats directly. See "Floats" below. |
| `time.Duration` (constants, arithmetic, `Nanoseconds`, `Microseconds`, `Milliseconds`, `Seconds`, `Minutes`, `Hours`, `Abs`, `Truncate`, `Round`, `String`); `time.Time` (`Add`, `Sub`, `Before`, `After`, `Equal`, `Compare`, `IsZero`, `Unix`, `UnixMilli`, `UnixMicro`, `UnixNano`, `Year`, `Month`, `Day`, `Hour`, `Minute`, `Second`, `Nanosecond`, `Weekday`, `YearDay`, `Date`, `Clock`, `AddDate`, `Truncate`, `Round`, `Format`, `UTC().String()`, `UTC`, `Local`, `In`); `time.Month` and `time.Weekday` with `String`; `time.Date`, `time.Parse`, `time.ParseDuration`, `time.UTC`, `time.Local`, `time.Unix`, `time.UnixMilli`, `time.UnixMicro`, `time.Since`, `time.Until`, `time.Sleep` | See "Time" below. |
| `unicode/utf8` (all functions); `unicode.IsLetter`, `IsDigit`, `IsNumber`, `IsSpace`, `IsUpper`, `IsLower`, `IsPrint`, `IsGraphic`, `IsControl`, `IsMark`, `IsPunct`, `IsSymbol`, `IsTitle`, `ToUpper`, `ToLower`, `ToTitle` and `To`; `math/bits` (all functions except `Div` and `Rem`) | Translations of copies of their Go source (`std/`), with proved contracts. No model is trusted. See "Standard library packages from their source" below. |
| `path.Join`, `path.Base`, `path.Clean`, `path.Dir`, `path.IsAbs`, `path.Split`, `path.Ext` | Lean models with proved specs (`lean/Go2Lean/Path.lean`). `path.Join` is `Std.pathJoin` and `filepath.Join` is `Std.filepathJoin`: the two panic differently on length overflow (#496), so they do not share a model or an opaque result. To prove that either does not panic, require twice the element count plus the sum of the byte lengths to be below 2^63. This accounts for separators even when the same string appears many times. |
| `binary.BigEndian` and `binary.LittleEndian`: `Uint16`, `Uint32`, `Uint64`, `PutUint16`, `PutUint32`, `PutUint64`, `AppendUint16`, `AppendUint32`, `AppendUint64` | Lean models with proved specs (`lean/Go2Lean/Binary.lean`): the value of the first bytes, the bytes of the value, and the round trip (`Binary.valueOf_take_bytesOf`). A slice that is too short panics, as in Go. `Uint16(b)` and `PutUint16(b, v)` do not keep `b`, so a function can give them the memory of an array that a caller lends (`mix(&h.v, &h.buf)`, `put(p[:])`). `PutUint16(b, v)` writes `b`, as an in-out call, and `b = binary.BigEndian.AppendUint16(b, v)` is an append. `binary.ByteOrder` as an interface is an error. |
| `hex.EncodeToString`, `hex.DecodeString`, `hex.Encode`, `hex.Decode`, `hex.EncodedLen`, `hex.DecodedLen`, `hex.ErrLength` | Lean models with proved specs (`lean/Go2Lean/Hex.lean`): two lower case digits for each byte, and the bytes of the pairs before the first error (`InvalidByteError`, or `ErrLength` for a last digit with no pair). The text decodes to the bytes (`Hex.decodeList_encodeList`). `Encode(dst, src)` and `Decode(dst, src)` write `dst`, as in-out calls, and panic if `dst` is too short, as in Go. `errors.Is(err, hex.ErrLength)` works; `hex.InvalidByteError` as a type is an error. |
| `filepath.Match(pattern, name)`, `filepath.ErrBadPattern` | Unix matching on bytes (`lean/Go2Lean/FilepathMatch.lean`), with the standard error sentinel for a malformed chunk that the matcher reaches. |
| `filepath.Join`, `filepath.Base`, `filepath.Clean`, `filepath.Dir`, `filepath.IsAbs`, `filepath.Split`, `filepath.Ext`, `filepath.ToSlash`, `filepath.FromSlash`, `filepath.Abs` | `Join` is `Std.filepathJoin` (#498), apart from `path.Join`; prove it does not panic under the bound in the `path.Join` row. The other operations use the `path` models and the path itself for `ToSlash` and `FromSlash`: the separator is `/` on the platforms of go2lean. With `GOOS=windows` or `GOOS=plan9`, a function of `path/filepath` in the code or in a contract is an error (#904). `filepath.Abs` of an absolute path is `Path.clean`; of a relative path it reads the working directory like `os.Getwd`, as an input (GoIO, a new opaque value per call, so two calls are never proved equal). Symbolic links are not resolved, as in Go. |
| `//lean:trusted` | The body is not translated; the contract is an axiom that the axiom check lists. The text after the directive (`//lean:trusted the reason`) is a reason that go2lean does not read (issue #890). The function can take an interface of the package or an `any`, but it is an error if its signature gives one: as a result, through a pointer, a slice or a map that go2lean sees it write, or as an argument of a function that it gets, also inside a slice, a map, a struct or a function (issue #867). go2lean reads the body only to see what it can change (see "The body of a trusted function" below). The model of the interface has a case only for the values that translated code can make, so a proof about another value (a pointer, a generic struct) would be wrong. It is an error also if the body gives only values that have a case: go2lean does not check the body. So these are errors too: a trusted function that nothing uses, or that only another trusted function calls (move its body into that function), and a variadic `Log(f string, a ...any)` that writes `a[0]`. Give the struct, and convert it in code that go2lean translates. An `error` is fine. A trusted generic function that gives a value of its type parameter (`Get[T any]() T`), and a generic function that uses it, cannot have a type argument with such an interface in it, also from another package, and also if the function only gives back a value that it got. If it takes one (`Each[F any](f F)`), the type argument cannot be a function that takes such an interface, as the body can call it. |
| `//lean:may_panic` | The contract permits a panic: the postcondition is true when the function returns. A caller that must not panic cannot use it. It does not permit a slice expression past the length (see the slice expressions above). With a reason after it (`//lean:may_panic the reason`) it is the same directive for each check: a recursion (#797), `time.Unix` (its model panics out of its range) and an `Error` method that can panic are errors (issue #890). So is an operand that can panic to the left of a call that need not return (issue #1855, see [Recover](#recover)). |
| `//lean:on_panic e` | The contract permits a panic, and `e` is true if the function panics. The limits of `//lean:may_panic` apply. See [Recover](#recover). |
| Concurrent programs: a `//lean:system` function and the functions, methods and function literals that it starts with `go`; buffered and unbuffered channels (`make`, `<-`, `close`, `range`, `v, ok := <-ch`), `select`, `switch` with a value or with conditions (not a type switch), calls of functions and methods with results, of the package and of the other packages of its module, `panic`, `sync.WaitGroup`, `sync.Mutex`, `sync.RWMutex`, and `defer` of their methods; shared memory (`&x`, `*p`, structs, `sync/atomic`) with a data race check | A state machine. See "Concurrency" below. |
| `//lean:may_block` | A `for` loop of the function can have no `//lean:decreases`, and the contract is for the runs that return. See "Loops that need not end" below. |
| `defer f(args)` | The arguments are evaluated at the `defer`; the call runs before each `return`, the last one first. A method of a nil interface, and a method with a value receiver of a nil pointer, panic at the `defer`, after the arguments, as in Go (issue #1840). A method of an interface of the standard library other than `io.Writer` and `io.Reader`, such as `fs.FileInfo`, is an error there. In a nested block (`if c { defer f(x) }`) a variable of the model has the call, or nothing if the `defer` did not run. In a loop, a variable has the list of the calls, and the loop invariant says that none of them panics (`DefersOk`); with `//lean:may_panic` it says nothing about them. In a function with `//lean:heap` or shared memory the invariant has no such part, so write the proof of the contract by hand or use `//lean:may_panic`. In a loop that a `goto` makes, the rules are those of a loop. A `defer` of a mutex or wait group method in a loop, and a `defer` anywhere in a function literal that stays a literal are errors: put the code in a function of its own (issue #928). So is a call of a function of the program with a parameter or a receiver that can hold a slice, a map or a pointer, if the function writes any such memory after the `defer` (an element, a field behind a pointer, an `append`, a variable whose address it takes, also a named result that a `return` with values writes, or a call that writes an argument or a package-level variable, or that calls a function value): in Go the deferred call sees the write (issue #971). Each write counts, because two names can have one memory. A deferred method with a pointer receiver on a package-level variable (`defer g.M()`) is always an error, as the plain call is. A deferred call runs on a panic only if it calls `recover`: see [Recover](#recover). |

## JSON text marshaling

`json.Marshal(value)` can call `MarshalText() ([]byte, error)` on a concrete nongeneric type declared in the current package.
The method must be declared directly on that value type.
The receiver may contain scalar values, arrays and structs without shared mutable storage.
Go boxes the argument as `any` before dispatch.
The top-level value is unaddressable, so `MarshalJSON` in the value's method set takes precedence and a pointer-only `MarshalJSON` method is irrelevant there.
A successful text callback produces a JSON string with HTML escaping and invalid UTF-8 replacement.
A callback error discards its bytes. Code can discard the wrapped error or compare a fresh local error with `nil`.
The error cannot appear in a loop contract.

The translator uses the same static method selection for declaration reachability and Lean definition order.
A missing or recursive method is an error.
The method and its direct helpers must have translated bodies in `GoM`.
The callback can write its own local storage and call selected library operations, including `errors.New`, `encoding/hex.Encode` and modeled `strconv` functions.
The checks exclude package variables, shared state, inputs, indirect calls, map ranges, and reslices whose upper bound can rely on spare capacity.
See `internal/translate/json.go` for the checked call policy.

## Shared memory

A slice parameter that a function writes (`a[i] = v`, a swap, or a call that writes it) is returned by the Lean function, and the caller takes it back. This is the same as Go when no other slice shares the memory. The translator rejects the code where memory can be shared, other than a move or a copy that is not written (see "Moves and copies that are not written" below):

- a copy of a slice variable (`b := a`),
- a slice expression (`a[i:j]`) in a function that writes a slice or returns the slice expression, other than as the argument of a call that writes it (see "Places as arguments" below), as a name for the place (see "Aliases to a known place" below), or used at once (`a[1:][0]`, `len(a[1:])`, `string(b[1:])`, or the argument of a call that does not write it and whose result does not share it),
- `append` other than `a = append(a, …)` and `a = append(a, b...)` on a local slice (see "Appends of a slice" below),
- a return of a slice parameter,
- two arguments of a call that can share memory, where the call writes one of them (see below),
- a slice in a struct literal.

**Places as arguments.** The argument of a call that writes it can be a place, not only a variable (issue #85, step 2 of `docs/design/shared-memory.md`):

- a field: `fill(s.items)`, `fill(p.items)` with a pointer `p`;
- an element of a slice: `fill(rows[i])`;
- a part of a slice: `sort.Ints(a[:k])`, `fill(a[i:j])`;
- the address of a place: `set(&x)`, `set(&p.conf)`, `set(&a[i])`, and a method with a pointer receiver on a value, `c.Add(1)` (Go takes the address of `c`).

The call gets the value at the place, and its final value goes back to the place after the call.
A part of a slice is `Slice.extract a i j` (the elements as a value), and the write back is `Slice.splice a i j r` (`lean/Go2Lean/Sub.lean`); both have proved specs.
The address of a place is `some x`, and the write back is `r.getD default`, as a contract reads a pointer.
The function can give the pointer back if the call is a statement of its own, so that nothing uses the result:
`p.flags.Set(1)` for a method `Set` that returns its receiver.
This is the same as Go when nothing else uses the memory during the call.
So the translator rejects:

- two arguments of the call whose places overlap, where the call writes one of them: one place is a prefix of the other (`t.f(t.items)`, where `f` writes `t`), or both are elements or parts of one slice (`swap(a[:k], a[k:])`).
  The translator does not try to show that two parts are disjoint.
  An argument that is a call, a literal or a conversion counts as each place whose memory it can share (issue #1545):
  `set(a, id(a))`, `set(a, T{s: a}.s)`, `setIDs(a, IDs(a))`.
  The summary of the called function says which arguments its result shares.
  Two arguments that the call does not write can share memory (`slices.Equal(a, a)`);
- a place in an entry of a map, in an array, or in a variable of the package;
- an index or a bound of the place with a call, or with a variable that the call writes (`set(&i, a[i])`), because the write back evaluates it again;
- a place in a parameter that is a struct or an array value (`fill(s.items)` with `s S`): the caller sees the writes to the slice, and `s` is a copy in the model;
- `&x` as an argument that the call does not write, and a method with a pointer receiver that does not write it on a value, if the function can keep the pointer (see the summaries below).

In a function or method, an entire `if` condition can be a boolean call of a function or method of the package that writes its arguments, such as `if it.Next()` or `if !parse(&cfg)`. The call runs after the `if` initializer, and both branches see the write.

**Parameters (issue #96).** Two more uses of a parameter are errors, because the model and Go differ:

- an assignment to a pointer, slice or map parameter that the function writes (`p = q`, `p = new(T)`, `a = make([]int, n)`, and `p, n := q, 1`, where only `n` is new).
  In Go the caller keeps its own pointer, and a write after the assignment goes to the new memory.
  In the model the parameter is in-out, so the caller would get the value of the new memory.
  Use a new variable for the new value. `p = nil` for a pointer parameter is not an error, also in an assignment of two or more values (`i, p = 0, nil`): no write goes through `p` after it, and the caller gets the value from before it.
  It is an error in a function literal, in a function with a deferred call that recovers, and where another target of the assignment names `p`.
  An invariant sees `p` as nil after it, and has no name for the value that the caller gets.
  A call that gets the address of the parameter and can set it is the same error (`cut(&s)` with `*p = nil` in `cut`, or `s.Push(1)` with a pointer receiver), if the code does not show that the callee only reads it or writes a part of it (`(*p)[0] = 1`).
  A parameter that the function does not write can take another value (`p = p.Next` in a loop that only reads);
- a write through a slice, a map or a pointer in a parameter that is a struct or an array value (`s.items[0] = 1`, `s.m[k] = v`, `delete(s.m, k)`, `*s.p = 1` with `s S`, `rows[0][0] = 1` with `rows [2][]int`), also for a value receiver and for the parameter of a function literal.
  The copy of `s` shares this memory with the caller's value, so the caller sees the write in Go.
  In the model `s` is a copy, and the write is lost.
  Pass a pointer. A write to a `bytes.Buffer` or a `strings.Builder` value in such a parameter (`s.buf.WriteString(x)`) is the same: the copy shares the bytes of the buffer (issue #98).
  A write to the copy itself (`s.n = 1`, `s.items = nil`) is not an error.

**Copies of struct values (issue #98).** A local variable that is a struct or an array value is the same as such a parameter. A write through a slice, a map or a pointer in it (`t.items[0] = 1`, `t.m[k] = v`, `*t.p = 1`, `fill(t.items)`), or to a `bytes.Buffer` or a `strings.Builder` value in it (`t.buf.WriteString(x)`), is an error:

- if the variable can be a copy of another value: `t := *p`, `t := ss[i]`, `b := a`, `for _, s := range ss`, `t := f()` (the result can share memory with the arguments), `switch t := x.(type)`. The value that it was copied from sees the write in Go, and the model writes only the copy. Use a pointer;
- or if a copy of the variable is made before the write: `b := t`, `ss = append(ss, t)`, `S{inner: t}`, `f(t)`, `ch <- t`. The copy sees the write in Go.

A variable is new if each value that it takes is the zero value or a composite literal whose slices, maps and pointers are new:
`make`, a literal, `nil`, `new(T)`, `&T{…}` or the result of a call.
Writes through a new variable are accepted, also in a loop that makes a new value in each pass and appends it after the writes.
A write to the copy itself (`t.n = 1`, `t.items = nil`) is not an error.
A call of a method with a pointer receiver on such a variable (`it.Next()`) is a write through it only if the method can write past the memory of the struct (`it.list.size = 0`, and not `it.index++`); the check follows the calls of the method, also into the other packages of the program, and takes a function of the standard library as one that can.

**Copies that share memory (issue #100).**
A local slice or map, or a local struct or array value with a slice, a map or a pointer in it, can take the value of a place: a variable, a field (`x := t.items`), an element (`r := rows[i]`, `t := ss[i]`), `*p` (`t := *p`), the value of a `range`, a field of a literal (`s := S{items: t.items}`), or a place that the result of a call can share (`x := t.Items()`, where `Items` returns `t.items`).
The copy and the place share the elements of the slices, the entries of the maps and the memory behind the pointers.
In the model the copy is a value with one owner.
So these are errors:

- a write to that memory through the place, when the copy is read after the write: `x := t.items; t.items[0] = 1; return x[0]`, `t := *p; p.items[0] = 1; return t.items[0]`, a call that writes through the place (`t.Reset()`), or a write to `ss[0]` in a `range` over `ss` that reads the value after it. In Go the copy sees the write, and in the model it does not;
- a write through a copy of a slice or a map to its elements or entries (`x := t.items; x[0] = 1`, `sort.Ints(x)`, `x := t.m; x[k] = v`), when the place is read after the write, or is in a parameter, a variable of the package or a copy. In Go the place sees the write, and in the model it does not. A write through a copy of a struct or an array value is the rule of "Copies of struct values" above.

These are not errors: a write to the place that does not reach the shared memory (`t := *p; p.n = 1`, `x := t.items; t.items = append(t.items, 1)`), a copy that is not read after the write, a copy or a place that takes a new value between the copy and the write (`x = make([]int, n)`, `t.items = nil`), a write in the other branch of an `if`, and the result of a call that gives new memory (`slices.Clone(t.items)`).
For a function of the package, or of another package of the program, the check finds the parameters whose memory each result can share; a function of the standard library gives new memory (the results that share memory, as `bytes.TrimSpace`, have the rules above).
The check is on the text: two places share memory if they have the same root variable and no two fields on their paths differ, and a call that writes through a pointer writes all the memory behind it.
So it is conservative: `x := t.items; t.f(); return x[0]` is an error if `f` writes anything behind `t`.
A slice or map parameter whose memory the function does not write can take the value of a place too (`hist = s.dict`), with the same checks.
A call that writes only the fields of a struct with no array in it does not reach the elements of a slice.
The same holds for a call of a `//lean:trusted` function whose body uses the pointer only to write fields (`s.n = 1`, `s.prev[i] = v` with an array `prev`) and to read fields that are numbers, booleans or strings.

**Stores that share memory (issue #104).**
The checks above follow the locals. A value that goes into another place makes a second name that they do not follow: a field (`u.items = t.items`), an element (`rows[i] = t.items`), a map entry (`m[k] = t.s`), a parameter (`a = t.items`), a variable of the package, an argument of `append` (`rows = append(rows, t.items)`), an element of a literal that goes into one of these (`u.s = S{items: t.items}`), or a channel.
The value can be a slice, a map, a pointer, or a struct or an array value with one in it.
A store is an error if the value can share memory with a place that lives on: a parameter, a field, an element, `*p`, a variable of the package, a local that is read after the store, or the result of a call that can share the memory of an argument (`u.items = t.Items()`).
This is so in a function that writes memory behind a slice, a map or a pointer (a store into a field of a pointer is such a write); a store into a variable of the package or a channel is an error in any function.

**A node that reaches itself (issue #1877).** In the value model a pointer is the one owner of what it points to, so a node cannot reach itself.
`b := &T{next: a}; a.next = b` is an error, also if nothing uses `b` later.
So is each assignment to memory of `a` of a value through which the code can reach `a`: `a.next = f(b)`, `a.next = &T{next: b}`, `a.next = xs[0]`, `*a = *b`.
So is `copy(a.kids[0].kids, a.kids)`, where a child gets its parent's slice.
A store of a part that is below `a` is fine (`a.next = b.next.next`, where `b.next` is `a`).
In an assignment of two or more values, each value counts: `a.next, c.next = c, b`, where `b.next` is `a`, makes a cycle too.
For nodes with a cycle, mark the type with `//lean:heap`.

**Two targets for one memory (issue #1887).** In an assignment of two or more values, one target can keep a slice, a map or a pointer while another target writes its memory: `a.next, c.k = c, 9`, `r, s[0] = s, 7`.
In Go `a.next.k` is 9. This is an error: use two statements, `c.k = 9` and then `a.next = c`.
A swap (`a.next, b.next = b.next, a.next`) is fine, as no target writes memory behind the other value.

**Memory that a new local holds (issue #1572).**
A function can take a slice or a map out of its parameter and write it through a new local:
`b := &Box{items: l.items}; l.items = nil; b.items[0] = 7`.
The same is so for a literal of slices, a conversion (`Ints(l.items)`) and `copy` into a new slice.
The function is accepted. The write changes memory that the caller gave, so a call is an error if the caller has another name for that memory and reads it after the call (`old := l.items; f(l); return old[0]`).

**A parameter in another parameter (issue #1620).**
A function can put a parameter that it only reads into another one:
`func (c *Command) SetIn(in *Input) { c.in = in }`, `n.edges = append(n.edges, e)`.
The caller then has two names for one memory, `c.in` and `in`, and go2lean knows it at each call: a write through one name is an error there if the other is read later.
This is also so if the place is an `any` or is in one: `h.x = S{s}` (issue #1708).
In the function it is an error if it writes the parameter that it stores, or puts it in two places.
So it is in a function literal, in a method that an interface can call, in a `//lean:trusted` function and in a package with a `//lean:system` function: there the caller does not know the function, or another goroutine can write the memory.

**A parameter that the function writes, in a new struct (#1566).** A function can write a pointer parameter, store it in a field of a struct that it makes, and give the struct back: `*p = x; v := new(T); v.f = p; return v`.
The caller then has two names for the memory, `p` and `v.f`, and go2lean knows it at each call: a write through one name is an error there if the other is read later.
`v := new(T); v.f = p; *v.f = x` is the same program, and go2lean reads it as `v := new(T); *p = x; v.f = p`: nothing else has the new struct, so nobody can see the order.
The three statements must follow each other, `v` must be the new struct, `f` a field of it, and `p` and `x` variables.
In other forms a write through one of the two names after the store is an error.

**The address of a variable that nothing uses again (#1566).** `o.level = &l`, `v, err := parse(s); p := &v; return p, err`, `&Stamp{at: &at}` and `append(ps, &n)` give the memory of a variable to a pointer.
If nothing else uses the variable after that, go2lean reads `o.level = &l` as `lNew := new(Level); *lNew = l; o.level = lNew`: only the pointer names the memory, so nobody can see that it is new.
The model then has the name `lNew`, or the name of the pointer in `p := &v`.
In `p := &v` it does so only if the function gives `p` to another place (`return p`, `h.v = p`). If not, `p` is an alias of the place `v` (issue #86), with no new memory.
What the variable holds follows the other rules: with `v := V{items: items}; h.v = &v` the caller still has a second name for the items.
The address must be a value that a statement in a block assigns or returns, a value of a literal there, or an argument that an `append` there adds. The variable is a local or a parameter.
It is an error, as before, if:

- the variable has another use in the statement, or below it in the function;
- a function literal inside the function that declares the variable uses it;
- something else can have its address: `&v`, `&v.f`, `v[:]` of an array, or a call of a method with a pointer receiver (`v.Init()`);
- a loop has the statement in it and not the variable, or the variable is one of the `for` or `range` itself;
- the variable is a named result, or the function has a `goto`;
- the value holds a lock, an atomic or a `strings.Builder`, which Go does not permit to copy.

A function that a concurrent program can run keeps the rules for concurrent programs, and the body of a `//lean:trusted` function does not change.

These are not errors: a new value (`make`, a literal, `nil`, `&T{…}`, `[]byte(s)`, the result of a call that gives new memory); a package-level error that nothing can write (`s.err = io.EOF`, or `ErrX` from `errors.New`); a new local that is not read after the store (`p := &N{}; …; u.p = p`), also when the reads are only past a `return` after the store; a store of the old value of the place itself (`u.items = grow(u.items)`, `l.head = l.head.next`); and a swap (`a[i], a[j] = a[j], a[i]`).
A rotation of three or more elements is not an error either if constants tell their indexes apart (`a[i], a[i+1], a[i+2] = a[i+1], a[i+2], a[i]`).
If two indexes can be the same, as in `a[i], a[j], a[k] = a[k], a[i], a[j]`, one value can get into two elements, so a later write to one of them is an error.
A copy of a new pointer into a local is the same:
`q := p` is an error in a function that writes through a pointer if `p` is read after it.
A function that writes nothing can put a place of an argument in a local and return it (`var s S; s.items = t.items; return s`): the result of a call then shares memory with the argument, and the caller follows it as above.

**Two names from a third one (issue #913).**
The checks above follow a copy to the place that it was copied from.
Two names can also come from a value that the function does not name, or does not use again: two results of one call (`return s, s`; `return s, T{s}`; `return s, s[:1]`; `return id(s), id(s)`), two fields or elements of one value (`P{s, s}`, `[]*T{p, p}`, `p.a, p.b = s, s`, a row that a loop appends two times), two locals (`a, b := s, s`), or a result and a function value that reads it (`return s, func() int { return s[0] }`). go2lean follows each pair of names that can have the same slice, map or pointer through the statements, the calls and the loops of the function, but not through all of them: see the shapes that this check misses, below.
The errors are:

- a write to the memory of a pair, when the other name can be read after the write (`s, t := Get(); s[0] = 5; return t[0]`), is an argument of the call that writes (`Set(s, t)`), or is in a parameter that the caller gets back (`w.a = s; t[0] = 5`). A write to `s[0]`, a call that writes `s`, `sort.Ints(s)` and `delete(m, k)` are writes; an `append` to `s` is one if the other slice can be longer;
- a parameter that the function writes, or a variable of the package, that has the pair in it when the function returns, or that has memory that another parameter or variable has;
- an append in a called function to a slice that can be shorter than another name of its memory (`b := p.a; p.a = p.a[:0]; p.add(5); return b[0]`), also when the called function makes it shorter, when the argument is a value that the function appends to and does not give back (`length(y)`, `P{a: y}.grow()`), and when the call is of a function value or a method of an interface, where go2lean does not know the function or knows each method that it can be (issue #980).
  The slice can be in an interface (`var g G = P{a: y}; g.grow()`), in a value of a type parameter (`apply(y, length)` for `func apply[T any](v T, f func(T) int) int`), or in what a library function gives to a function or a `Less` method that appends: the elements of a slice or a map (`slices.IndexFunc(ps, func(p P) bool { return p.grow() > 0 })`, `sort.IsSorted(byLen(ps))`), or the whole target of `slices.BinarySearchFunc`: each is the same error. go2lean counts a function that it does not know, such as a parameter `f`, as one that appends to each argument that can reach a slice.
  Without another name that can be longer, the call is permitted.
  A method value of a method with a value receiver that appends to a slice of it (`f := p.grow`) is always an error: write `f := func() int { return p.grow() }`.
  So is a method value of a method whose result can share the memory of the receiver (`f := p.rows; s := f(); s[0] = 7`), as is a function literal with such a result: call the method, or give a copy.
  The check knows that a called function cuts a slice and appends to it, but not in which order, so a function that appends first is an error too;
- an append, in a function with a parameter such as `p P`, to a part of `p.a` that the function made shorter (`p.a = p.a[:0]; p.a = append(p.a, 5)`): the caller has the longer slice;
- a part of a slice that ends before the slice does, as the argument of a function that appends to it (`length(x[:1])`): the append writes `x[1]`. Give it a copy;
- a function whose results share memory with each other, as a function value, as a function literal, or as a method that an interface can call: the caller does not know which function it calls.
  In the model, an interface of the program can call a method of a struct of its package that implements it. It can't call a method with a pointer receiver, as it holds no pointer to a struct, unless the struct embeds the pointer. For an interface of the standard library or one with no name, each method with the name counts;
- an argument with a slice, a map or a pointer for a `...` parameter, when the function writes the memory behind it (`func Set(a ...*T) { a[0].n = 5 }`): Go puts the arguments in a new slice, but the caller sees the write.

These are not errors: a function that returns such a pair, and a caller that only reads it; a write after the last use of the other name; a name that gets a new value before the write; and names with new memory of their own (`return &T{}, &T{}`, a loop that appends `make([]int, n)`).
A method of a generic type that stores its argument (`func (s *Stack[T]) Push(v T)`) is permitted, and the check is at the call:
`s.Push(1)` has no memory to share, and `s.Push(p); p[0] = 5` with a slice `p` is an error if `s` is read after it.

The check does not compare the bounds of two parts of a slice, so `l, r := Split(s)` with `return s[:i:i], s[i:]` and then `l = append(l, x)` or `l[0] = 1` is an error if `r` is read after it. It knows that two elements differ only for constant indexes, and for the index variable of a loop that nothing else changes. Use one name, or copy the memory (`slices.Clone`).

**Appends of a slice (issue #94).** `a = append(a, b...)` appends the elements of `b` to `a`.
The result goes back to the same place, as for `a = append(a, v)`: a local, a field or an element (`x.f = append(x.f, b...)`, `rows[i] = append(rows[i], b...)`).
In an append function, `return append(p, b...)` is the same for its parameter `p`.
`b` is a slice of the element type of `a`, or a string for a `[]byte` (`p = append(p, s...)`, the bytes of `s`).
In the model this is `Slice.pushAll`: the elements of `a` and then the elements of `b`, with a proved spec (the length, and each element).
Go reads `b` before it writes `a`, and so does the model, so `b` can be `a` itself (`a = append(a, a...)`), a part of it (`a = append(a, a[1:]...)`), or a name for a part of it (`h := a[:k]; a = append(a, h...)`) that is not used after the append.

**A delete and an insert in a slice whose elements hold memory (#1566).** `copy(s[i:], s[i+1:])` leaves the last element in the slice two times, and `copy(s[i+1:], s[i:])` the element `s[i]`.
If the elements hold a pointer, a slice, a map or a value of a type parameter, these are two names for one memory, so such a copy is an error, but not if the next statement writes over one of the two:

- `copy(s[i:], s[i+1:]); s[len(s)-1] = x`, a delete;
- `copy(s[i+1:], s[i:]); s[i] = x`, an insert. The copy can be in an `if` with nothing else in it and no `else`: `if i < len(s) { copy(s[i+1:], s[i:]) }; s[i] = x`.

Then the elements only moved. go2lean no longer knows the index of an element that has another name (`y := s[1]` before the delete), so a write to any element is an error if `y` is read later.
`s` is a local, a parameter or a field of one (`n.edges`, `*s`), and `i` a constant, an `int` variable, or one with a constant added or taken.
`x` is a constant, a variable or a literal of these: it cannot read `s`, call a function or panic, so nobody can see the slice between the two statements. Only `var` declarations with no value can be there (`var zero T`).

**An append to a new slice (#1566).** `append([]T{x}, s...)`, `append([]T(nil), s...)`, `append(make([]T, n), x)` and `append([]byte("x"), b...)` can be anywhere in an expression: `return append([]string{c.Name}, c.Aliases...)`, `&U{s: append([]int{}, d...)}`.
The result is new memory, so it is also the way to copy a slice.
It is an error if an element can hold memory (a pointer, a slice, a map, an interface, or a struct with one): Go copies the elements as they are, so the two slices would share that memory.

Go copies the elements of `b`, so after the append `a` and `b` share no memory, as in the model, and `b` can have room to append.
If the elements are pointers, slices or maps, the two slices then have the same elements: the append is a store of `b`, as `rows = append(rows, t.items)` is (see "Stores that share memory" above).
These are still errors: `c = append(a, b...)` where `c` is not `a` (the two slices can share memory), `a = append(a, b...)` on a slice parameter (the result can share memory with the caller's slice), unless the function is an append function for it (see below), and a name for a part of `a` that is used after the append (an append to it in Go writes the memory of `a`).

**Append functions that append to their parameter (issue #121).** An append function can append to its slice parameter `p` before it returns it, as the helpers of `go-toml` do:

```go
func appendKey(b []byte, k string) []byte {
	b = append(b, '"')
	b = append(b, k...)
	b = append(b, '"')
	return b
}
```

Each write of `p` is `p = append(p, …)`, with values or with `b...`, or `p = F(p, …)` for another append function `F` (also `utf8.AppendRune`).
There can be any number of them, also in a branch or a loop.
Each `return` gives `p`, or an append of `p` as above.
`&p` is not taken, and a function literal does not assign `p`.
In Go each of these appends can write the memory of the caller's slice past its length, as an append in a `return` can, and the caller must assign the result to the same variable as for each append function, so the old slice has no other name.
In the model `p` is a local that the appends change, and the function returns it.

These are still errors: a function that returns something other than `p` or an append of `p` (`return nil` after an append to `p`), that writes `p[i]`, or that calls `slices.Insert` or `slices.Delete` on `p` (they move the elements in the memory of the caller's slice): then the appends to `p` are appends to a slice parameter.
A second name for `p` (`q := p`), `p` stored in a field, and `p` read by a function literal that is made before an append to `p` are errors, as for other locals.
Two checks are new, for each append function.
A value appended to `p` that shares memory with `p` (`p = append(p, p[0])` with pointer, slice or map elements, or `p = append(p, p...)`) is an error: in Go the result has two names for the memory of the element, and the caller cannot know it.
And the call `v = F(v, …)` is an append to `v` for the checks of copies (see "Copies that share memory" above): if `v` is a copy of a field (`v := t.items`) and the field is used after the call, the call is an error, as `v = append(v, x)` is.

**Moves and copies that are not written (issue #87).** Some copies are the same in Go and in the model, and the translator accepts them:

- a move: the first name is not used after the copy.
  `b := a` where `a` is not used after it, `s.items = items` where `items` is a local that is not used after it, `return S{items: items}`, `out := append(base, v)` where `base` is a local that is not used after it, and `s.items = s.items[:n]` (the field takes a part of its own value).
  Only one name is left, so it is the one owner, as in the model.
  A full slice of a local array is a move too in `return buf[:]` and in a struct literal for a new local, `r := reader{b: buf[:]}`, if nothing names `buf` after that, in a write either.
  A part of a local array, `st := buf[:n]`, is a move to a new local if nothing names `buf` after that and the bounds do not name it. An array that `runtime.Callers` filled can be moved too.
- a copy that is not written: neither name is written while both are used. `b := a; return a[0] + b[len(b)-1]` is the same in Go and in the model, because no write can be seen through the other name. The first name can be a parameter that the function does not use again (`rest := src`).

A use counts if it can run after the copy: a later use in the text, a use in a later pass of a loop around the copy, and a use in a function literal.
A use past a `return` that follows the copy does not count, if no `break`, `continue` or `goto` is between them.
A use in the other branch of an `if` does not count.
An `append` writes past the length of the slice, so it is a write only for a copy that can see it: the result of an `append` or of a call.
The check is in one place, `internal/translate/liveness.go`, and the checks of #98, #100 and #104 use it too.

These are still errors: a move of a parameter, a field, an element or a variable of the package (the place lives on, so it is not a move); a part of a slice that is returned, unless it is a part of a local that owns new memory (`b := make([]int, n); …; return b[:k]`); and the moves of pointers where the first name lives on (`q := p`).
A return of a pointer (`return &x`) translates since issue #88 (see below).

**Parameters in a local struct (issue #1985).** Code that is split into methods often puts its parameters in a struct that lives as long as the call:

```go
func (t *table) Compress(src, dst []byte) int {
	h := ctx{t: t, src: src, dst: dst}
	t.n++
	return h.run() // writes h.t.hash and h.dst
}
```

In Go `h.t` and `t` are one pointer, and `h.dst` and `dst` are one slice. In the model the parameter moves into `h`: after the literal `t.n` reads and writes `h.t.n`, and the function gives the caller `h.t` and `h.dst`. A parameter that nothing writes, as `src`, is not given back.

The rules make sure that `h` is the only other name for the memory:

- `h := T{…}` is a statement of the body itself, not of a branch or a loop, and the function has no `defer`, `go` or `goto`;
- `h` and the parameters are used only as a place that is read or written (`h.t.n`, `dst[i]`), or as an argument or a receiver of a call that does not keep it and gives back no memory of it. A function literal that uses one of them, a copy `g := h`, a second name such as `o := t.opt` before or after the literal, and one parameter in two fields are errors;
- `h`, the field and the parameter get no new value, in the function or in one that it calls with `h`. So `h.dst = h.dst[1:]` is an error, also in a method, and so is `dst = nil`. go2lean looks for an assignment to a place of the type of the field, as for `n := l.head` and a call (see "Aliases" below).

**Return of an append to a slice that the caller gets back (issue #987).**
`return append((*p)[i:], v)` translates in a function that writes its parameter `p` of type `*[]T`.
A function literal that go2lean makes a function of (issue #928) has this form for `return append(stack[i:], v)` when it changes the variable `stack` around it.
The append writes past the end of `*p`, so `*p` has the same value after it, and the result is a new slice in the model.
In Go the two share memory, and the result is longer, so in the caller each write that one of them sees is an error while the other is used:
`r := cycle(&s, v); s = append(s, w); return r[len(r)-1]`, a write to `s[1]` or to `r[0]`, and a second call that appends to `s`.
So is a call when another name of the memory of `s` is longer than `s`.
A call with `&s` where the result can share the elements of `s`, but not hold `&s`, is permitted for any function under the same rules (`return (*p)[1:]`), if the elements hold no slice, map or pointer.
`*p = (*p)[:n]` is a move, as `s.items = s.items[:n]` is.

The form is only this one: the append is the only result; its first argument is a part of `*p` with no end (`(*p)[i:]`, not `(*p)[i:j]`); the values have no call, and are not `b...`; the elements hold no slice, map or pointer; and the function has no `defer`. For a parameter `s []T` it stays an error: the caller does not get `s` back.

**Aliases to a known place (issue #86).** A new local can be a second name for a place in a function that writes (step 3 of `docs/design/shared-memory.md`):

- `p := &x`, `p := &s.f`, `e := &a[i]`: the address of a variable, a field or an element;
- `n := l.head`, `q := p`, `n := a[i]`: a pointer that is in a place;
- `b := a[i:j]`: a part of a slice;
- `b := l.buf`: a slice in a field, if the function writes elements through `b` (issue #1943), or reads `b` after a call that can write them through `l` (issue #1969).

One statement can have more than one of them, also with other values: `h, k, n := &l.head, &l.tail, l.size`.

The translator does not make a copy. Each use of the name is a use of the place:
`p.f = 1` writes `x.f`, `*e += 1` writes `a[i]`, `n.Val = v` writes `l.head.Val`, and `b[k] = v` writes `a[i+k]`, after the bounds check of Go on `k` against `j - i` (`Slice.partIdx`, with a proved spec).
`len(b)` is `j - i`. The index and the bounds are the values when the alias is made, as in Go: the translator puts them in new locals (`e_i`, `b_lo`, `b_hi`), so a new value of `i` later does not move the place.
A write through either name is seen through the other, as in Go.
The function must not panic where Go does not, so the place is read where the alias is made (`let _ := …`), and that read panics where Go panics.

These are errors, and the alias is then the error of the rules above:

- a new value of the root or of a step of the path while the alias is live (`a = b`, `l.head = m`, `s.items = nil` for `e := &s.items[0]`), also through a call that can write it (see below), `&a`, or another alias of it (`*q = nil` for `q := &s.items`). For a path through a `//lean:heap` node (`q := &p.next.n`), a write of the same field of any node of the type is an error, also in a called function (issue #1096);
- a new element of the slice while a name of it is live (`n := ps[1]` or `e := &ps[1].k`), also through a part of the slice: `copy(ps[1:], x)`, `clear(ps[1:])`, `set(ps[1:])`, `slices.Reverse(ps[1:])` and `ps[1:][0] = x` can each write `ps[1]` (issue #1687);
- `append` to the root while the alias is live, because `append` can move the elements;
- a new value of the alias itself (`p = &y`), and a use other than a read, a write or a call through it: a return of it, a store of it, a copy of it, a range over it, an `append` to it, and a use in a function literal, a `defer` or a `go`;
- an alias whose name is also the name of another variable of the function, and an alias in a contract: a contract names the place itself (`a[i]`, not `e`).

The check is Go code on the text, in `internal/translate/alias.go`, before the other checks. It writes each use of an alias as its place, and the other checks then see the place, as if the program named it. `copy` takes an alias `b := a[i:j]` or a part of it (`copy(b[n:], b[:n])`) as its arguments if the elements hold no memory (issue #1452). The model puts the final value of the part of the part back in the part, and then in the slice. For another function, and for a part with three bounds, a part of `b` is an error. A part of an alias `b := l.buf` is a part of `l.buf`.

A call that writes its argument `l` can leave `l.head` as it is: with `n := l.head`, `l.bump()` is no error if `bump` only does `l.head.Val++` (issue #1969). The translator looks for an assignment to a place of the type of `l.head` in `bump` and in the functions that it calls, and not at the name of the place. What it cannot see counts as one: a call of a function value or through an interface, a `go` statement, `unsafe`, a type parameter, and a function of another package (other than those of `bytes`, `cmp`, `encoding/binary`, `math`, `math/bits`, `strconv`, `strings`, `unicode` and `unicode/utf8`, if their parameters do not lead to such a place).

**Summaries of functions (issue #88).** The translator computes a summary of each function of the program (step 5 of `docs/design/shared-memory.md`, section 3.5).
It says which pointer parameters the function keeps, and which results are a place of a parameter.
A function keeps a parameter if it stores it (or a place of it) in a place that lives after the call: a field of a parameter, a variable of the package, a map, a channel, a function literal, a `go` statement, or a call of a function that keeps it.
A result is a place of a parameter if it is the parameter, a field of it, or a pointer read from it (`return l.head`).
The summary of a function of another package of the program is computed from its code.
A function of the standard library keeps a pointer if its model is a method or writes the pointer, and if it has no model.
A call of a function value or of an interface method keeps all its arguments.
With the summaries, these translate:

- `&x` as an argument of a call that does not write it and does not keep it: `sum(&p)`. The model passes `some x`, and nothing changes `x`;
- a method with a pointer receiver on a value that is a variable or a place, if the method does not keep the receiver: `c.Next()` with `c Counter`;
- `return &x`, where `x` is a local or a place of a pointer parameter, and `x` is not used in a function literal, a `defer` or a `go`: the pointer is a move.
  The address can also be in a new value that the return makes: `return &Part{parent: b, conf: &b.conf}`, `return []*Conf{&b.conf, &b.confs[0]}` (issue #1566);
- a return of a place of a parameter: `return l.head`, `return p.items`, `return a[1:]` for a slice parameter `a`;
- the same through a variable, in a function that writes no slice, map or pointer: `a = a[1:]; return a`, `rest := bytes.TrimSpace(b); return rest`, `b := a; return b`. The elements must hold no slice, map or pointer. If the function writes a slice, it is an error: the caller gets a parameter that a function writes back, and after `a = a[1:]` that would be the part;
- the result of a call that gives new memory, as a new value: `c := NewCounter(); c.n = 5`.

The caller of a function whose result is a place of a parameter takes the result as a copy of the argument: a read through it is the same in Go and in the model, and a write through it, or through the argument while the result is used, is an error (level 2). These are errors too:

- `&x` or a method with a pointer receiver on a value, if the function keeps the pointer, or if its result can hold it or share its memory. The result can share it if the program reads only its length or compares it with nil (`len(t.Command()) > 0`), because nothing keeps the result;
- a call whose result is a function value that holds the memory of an argument, unless the call is called at once (`h(p)()`) or its result is not used: in Go the function reads the memory as it is when it runs, and the model has the value at the call;
- `return &p.n`, where `p` points to a `//lean:heap` node: other pointers to the node reach the place after the return.
  A `//lean:trusted` function gets a simple rule for such an address, since a value can go through code that go2lean does not see (issue #1095).
  The function is an error if a value that lives after the call (a result, or memory of a parameter or of a package-level variable) can hold memory of the type of the address, and the body, or a function or a method of the package that it can run, does one of these: it takes the address of a place in a node (`&p.n`, `p.a[:]`, a method with a pointer receiver on `p.c`) for a use that is not in a list of safe uses; or it gives the node to code that go2lean does not see (another package of yours or of another module, `reflect`, a template, a function value of a parameter or of a package-level variable).
  An `error` can hold such an address only if the program can make an error with memory in it.
  The safe uses are a read or a write of the place, `len`, `copy`, `append(s, p.a[:]...)`, a local variable or a parameter of a function of the package with only such uses, and functions of the standard library that keep nothing (`json.Unmarshal(b, &p.n)`, `fmt.Sscan`, `slices.Clone`, `sort.Ints`).
  With `unsafe`, the type of the address says nothing, so such a use of the address is always an error.
  If a node has a slice or a map, giving the node to code that go2lean does not see is always an error too: the code can put a slice of another value in the node.
  A method that only the library calls (`Len` for `sort.Sort`) must use a slice or a map of a node by the rules of a translated function.
  A trusted function that copies a node with a slice or a map (`c := *p`) is an error too.
  So is one that converts a pointer to a node, or to a type with the same fields, to a pointer to another marked type, or to a plain type for a use that is not safe (`return (*Z)(p)`);
- `return &x` of a variable of the package, of a slice parameter or an element of it (`return &a[0]`), or in a function with `defer`, also in a new value; and a return of a place of a parameter as an interface value (`error`, `any`);
- a result that is a slice of an array in the memory of a parameter: `return id(s.arr[:])` with `s *S`, where the result of `id` shares its argument. A write of `s.arr[0]` or `*s` changes the result in Go. Return a copy.

The summaries are in `internal/translate/keeps.go`.

The library functions follow these rules:

- Direct calls on `encoding/base64.StdEncoding` support `EncodedLen`, `EncodeToString`, `Encode` and `DecodeString`.
  The receiver must stay fixed.
  The check rejects other uses that could replace the variable or expose its pointer, including in packages that can run with this one.
  It can reject harmless uses too.
  Raw and URL alphabets, custom encodings, aliases and method values are outside this model.
- `Encode(dst, []byte(s))` requires a string conversion for fresh source storage and the usual writable destination.
  It keeps the suffix beyond the encoded bytes.
  A short destination panics.
  Encoded strings must fit in a Go `int`.
  `DecodeString` accepts CR and LF and nonzero trailing bits as Go's standard padded decoder does.
  It returns complete bytes before an error and a `CorruptInputError` with the original byte offset.

- `slices.Clone` and `maps.Clone` make a copy, as in Go, so the result can have a new name (`b := slices.Clone(a)`), if the elements are values.
  Go copies each element as it is, so for a slice, a map, a pointer or an interface in an element the two copies share its memory (`b := slices.Clone(a); b[0][0] = 3` changes `a[0][0]`), and the model copies deeply.
  It is an error for `slices.Clone`, `slices.Concat`, `slices.Repeat`, `slices.Collect` and `maps.Clone` when an element type has a slice, a map, a channel, an interface other than `error`, a type parameter, or a pointer that is not to a `//lean:heap` type (#519).
  `[]int`, `[]string` and `[]struct{…}` of values are fine; `[][]byte` is an error.
- `slices.Equal`, `slices.Contains`, `slices.Index`, `slices.Compact` and `maps.Equal` compare elements with `==`.
  The model has no address for a pointer, so it compares the pointed-to values (`[]*int{new(int)}` and another one are equal in the model, not in Go).
  They are errors when an element type has a pointer that is not to a `//lean:heap` type, a channel, an interface, an unresolved `comparable` type parameter, or such a type in a struct or array (#517).
  `slices.Sort`, `Max`, `Min`, `BinarySearch`, `Compare` and `cmp.Compare` take ordered types, which have no pointers.
- `==` of generic code on a type parameter with the constraint `comparable` compares the same way.
  So a type argument for such a parameter is an error if it is or has a pointer (other than to a `//lean:heap` type), an interface, an error, a `time.Time` or a float (issue #1122):
  `Eq(&S{1}, &S{1})`, `Set[*T]`. A contract of the generic code itself is about the other types: go2lean does not see a caller outside the model that gives such a type.
- `x.Sort()` writes the sorted strings back to `x` for a fresh local `x := make(sort.StringSlice, n)`.
  The other allowed uses are indexing, `len` and ranging over `x`.
  After local alias simplification, the translator rejects remaining aliases, element addresses, captures, method values and deferred calls.
  The call must be a statement outside any range loop.

- `sort.Ints`, `sort.Strings`, `slices.Sort`, `slices.Reverse`, `maps.Copy` and `maps.DeleteFunc` write their first argument, as a function of the package that writes a slice parameter: the argument is in-out.
- `clear(s)` of a slice, a part of a slice (`clear(s[1:3])`) or an array (`clear(a[:])`, also a part of one behind a pointer that owns it) writes its argument, as `copy` does: each element gets the zero value of Go. `clear` of a map, of a package-level array, and of memory with a second name are errors.
- A declared function can return `a[:]` when `a` is a local array or a by-value array parameter, with no shared memory in its elements.
  The caller receives the backing storage with length equal to capacity.
  A synchronous write-back call such as `hex.Encode(a[:], src)` or `copy(a[:], src)` may fill the array first.
  Taking its address, returning a second view, and letting a closure or a callee retain its storage are errors.
  A `copy` source can be a read-only view of a separate array held by value, as in `copy(node[:], uuid[10:])`.
  Returning a package variable's slice or map is rejected, including through a local alias, a nested result or a function literal (issue #695).
- `r.Read(p)` and `io.ReadFull(r, p)` (an `*os.File`, an `io.Reader`, a `*strings.Reader`, a `*bytes.Reader` or a `bytes.Buffer`) and `utf8.EncodeRune(p, r)` write the bytes of `p`, so `p` is in-out, as for `p[i] = v` (issue #141).
  A function that reads into its slice parameter, also into a part of it (`r.Read(p[1:])`) or into a slice behind a pointer parameter (`r.Read(b.buf)`), gives it back, and the caller sees the new bytes.
  A read into a slice in a struct or array value (a parameter, or a local copy of one) is an error, as for any write through it.
  So is a call through an interface of a method that writes its slice or pointer parameter: the dispatch of a method gives only the results.
  `io.ReadFull(r, p)` has the model of `Std.readerReadFull` (issue #381): the count, the error (`io.ErrUnexpectedEOF` for a short read that ends in `io.EOF`) and the new `p`, of which no byte past the count is known (the Reader contract lets a read use all of `p` as scratch).
  `p` can be a part of a named array, such as `uuid[:]` or `a[1:3]`, when the array is a local variable or a field of a local struct value, with no pointer or element on the way: a slice of an array shares its memory, so the model takes the part out of the array and splices the bytes back after the call, whether the read is full, short or an error.
  A slice expression of such an array that a call uses at once and does not keep is not an error (issue #398): an argument of a function that only reads it and whose results share nothing (`hex.Encode(dst, uuid[:4])`), `string(buf[:])`, `len(a[2:])`, an index.
  The same call must not write a part of the same variable (`hex.Encode(a[:4], a[4:6])` is an error), and a slice that is kept (`t := a[:]`, a result, a field) is an error: another slice would see the bytes in Go.
  The reader calls reject a part of an array behind a pointer, in a slice or in a parameter that the function writes.
  The built-in `copy` supports an array behind an owned pointer as described above.
  `crypto/rand.Reader` is an `io.Reader` that the model does not know (issue #439):
  `io.ReadFull(rand.Reader, p)` is an input with a new tick for each call, so a proof can say nothing of the bytes and cannot equate two reads.
  Nothing is provable about the bytes, which is the point of the input.
  A comparison of two readers (`r == rand.Reader`) and an assignment to `rand.Reader` are errors: the model has one value for all readers.
  `net.Interfaces()` is an input (`Std.netInterfaces`, `lean/Go2Lean/Net.lean`): a new tick for each call, so two calls give tables that a proof cannot equate.
  The fields `Index`, `MTU`, `Name`, `HardwareAddr` and `Flags` of an element can be read, including through a pointer, and `net.Flags` supports unsigned integer operations; a write through a field, a comparison of the table with nil, a comparison of the pointers of two elements and a variable of the type `net.HardwareAddr` are errors (the table is a value in the model, and Go's elements and hardware addresses share memory).
  The other calls that write into a slice (`io.ReadAtLeast`, `crypto/rand.Read`, the `Put` functions of `encoding/binary`, `strconv.AppendInt` and the other `Append` functions of `strconv`, `h.Sum(b)` of a `hash.Hash`, and the built-in function `clear`) have no model, and are errors.
- `slices.Insert`, `slices.Delete` and `slices.Compact` are append functions: the result can share memory with the slice argument.
  The translator permits them only as `v = slices.Insert(v, …)` on a local slice `v`, and as `return slices.Insert(p, …)` in an append function for its parameter `p`.
  On another slice parameter they are rejected, because Go moves the elements in the caller's memory.
  A function that calls them is a function that writes a slice, so it cannot have a slice expression.
  Go 1.22 and later write zero values after the new length in `slices.Delete`.
  With these rules no code can read them, so the model does not have them.

In Go the results of `bytes.TrimSpace`, `bytes.TrimPrefix`, `bytes.TrimSuffix`, `bytes.Trim`, `bytes.TrimLeft`, `bytes.TrimRight`, `bytes.Split`, `bytes.Fields`, `bytes.Cut`, `bytes.CutPrefix`, `bytes.CutSuffix`, `bytes.SplitN`, `bytes.SplitAfter`, `bytes.SplitAfterN`, `bytes.TrimFunc`, `bytes.TrimLeftFunc`, `bytes.TrimRightFunc` and `bytes.FieldsFunc` share memory with the argument.
The model gives a copy, as for a slice expression `a[i:j]`.
So the same rules apply: these calls are rejected in a function that writes a slice, and a function cannot return such a result or a slice expression, or put it in a struct or a slice, also through a local variable, an element or a `range` value.
A use that only reads, such as `len(bytes.TrimSpace(p))` or `string(bytes.TrimSpace(p))`, is permitted.
Go gives a nil slice for some empty results; the model has no nil slice that is different from an empty slice.

The same rules apply to maps: a copy of a map variable, a return of a map parameter, and the same map two times in a call that writes it are rejected. A map of pointers is rejected, because `m[k]` would be a second name for the same memory (mark the type with `//lean:heap`: an address is a value).

**Maps of slices and maps of maps (issue #987).**
`map[string][]string` and `map[string]map[string]int` translate, and `m[k]` is a place, as a field or an element of a slice is:
`m[k] = append(m[k], v)`, `m[k][i] = v`, `m[k][j]++`, `delete(m[k], j)`, `m[k] = map[string]int{}`, and a `range` over `m[k]`.
The rules of shared memory above are the rules for `m[k]` too.
These are errors: `x := m[k]` and then a write through one of `x` and `m[k]` while the other is used (also `m[j]`, if go2lean does not know that `j` is not `k`); a write through the value of a `range` over `m`; `m[j] = m[k]`; a swap `m[j], m[k] = m[k], m[j]`; and a store of a slice or a map that something else holds, as `d[task] = gens` with a parameter `gens`: write `d[task] = maps.Clone(gens)`, or `slices.Clone`.
`m[k]` as an argument of a call that writes it (`sort.Ints(m[k])`) is an error: use a copy (`s := slices.Clone(m[k]); sort.Ints(s); m[k] = s`).
`m[k] == nil` translates; for a slice in `m` it is an input for an empty slice, as for a slice in a field (issue #948).
A map of slices or maps in a variable of the package that a function changes is an error; see "Types that contain themselves" below.

**Types that contain themselves.** A field of the struct `T` can be a pointer or a slice of the struct itself: `next *T`, `kids []T`, `kids []*T`, `kids *[]*T`, or a named type of such a slice (`kids edges`, for `type edges []T`).
Lean permits no `Slice` of a structure in the structure itself, so the model of `T` has the array of the slice, `kids'raw`, and a function `T.kids` that gives the `Slice`. In a contract and in a proof, `t.kids` is the slice, as for other fields.
`v.sub = append(v.sub, v)` for a struct `v` is an error: the Go compiler (1.24 to 1.27, with optimization) can write `v.sub` before it copies `v`, which is not what the Go specification says. Use `t := v` and then `append(v.sub, t)`.
Another slice, array, map or function type that can hold a value of its own type is an error, because Lean cannot define it:
`type L []L`, `type M map[string]M`, `type T struct{ kids map[string]T }`, `type T struct{ kids [][]T }`, `type M map[string]func(M)`.
In `T` without `//lean:heap` each node has one owner, as with `next *T`. With a second pointer to a node (a parent, or an index of the nodes), or with a map of them, mark `T` with `//lean:heap`: then a pointer is an address, and a node holds no other node.
A struct with a field of such a type still has a model, without that field: see "A field with no model" below.
Two structs that name each other (`type list struct{ root *entry }` and `type entry struct{ in *list }`) have no model of the fields of the cycle, also with more structs in it: Lean defines a structure from the ones before it. See "A field with no model" below.
Mark them with `//lean:heap`, or remove a field of the cycle.
A generic struct can point to itself only with its own type parameters: `next *T[int]` in `T[X]` has no model of that field (issue #1816).
Two marked types can also point to each other, and a marked type can reach itself through a struct (`edges []edge`, where `edge` has a field `*T`).
In the model the addresses of such a type have a tag of their own, `Ref T.Tag'` in place of `Ref T`.
A proof uses it as any other address.
Or keep the nodes in a slice or a map outside the node (`nodes map[string]*T`, `children map[string][]string`).

**A place that calls a function.** Go makes the calls in a target once, before the calls in the value:
`s[next()]++`, `m[key()][0] += 4`, `n.next().v++`, `delete(m[key()], j)` and `s[next()] = next()` call the function as often as Go does, and in the same order, also when a call only prints, reads an input, panics or exits (issue #1029).
Go does not say if a read or a panic of the target or the value itself (`s[i] = f()` with `i` out of range, `s[f()] = 1 / z`) comes before a call.
The model takes one order, which can differ from the one of the compiler.
In an assignment of the results of a call (`s[i] = f()`, `s[w[0]], ok = f(w)`), the model makes the calls in the targets, then the call on the right, and then the other reads in the targets, as the compiler does.
The compiler treats a builtin function (`min`, `max`, `len`, `cap`) and a type assertion as a call:
`s[min(w[0], 2)] = f(w)` reads `w[0]` before the call, and `s[w[0]+1] = f(w)` reads it after.
An index in another form that reads what the call writes (`m[pt{w[0], 0}] = f(w)`, `m[w[0] < 2] = f(w)`) is an error (issue #1204): write the index to a variable.
So is a key of a map that is not a string or an integer of 8 bytes, or of a map with elements of more than 128 bytes, also for a map in the index (`z[m[uint8(w[0])]] = f(w)`): the compiler can copy such a key before the call.
For a field of a `//lean:heap` node that a call in the statement writes, see "The order of evaluation" below.
Two places with the same text are two places if a function in them changes the program or reads an input:
`s[next()] = append(s[next()], v)`, `s[next()] = append(s[next()][:0], v)` and `s[next()], s[next()] = s[next()], s[next()]` are errors.
Write the index to a variable. A multiple assignment is an error if one target is a place that an earlier target can hold through a slice, a map or a pointer (`s[0], s[0][1] = row, 2`):
Go writes the second value to the old row. go2lean does not compare the indices here, so `s[0], s[1][0] = row, 2` is an error too: write one assignment for each.

`docs/design/shared-memory.md` is the design that will accept most of these uses. `go2lean needs` gives, for each use, the rule of the design that would accept it (see section 3 of `docs/tutorial.md`).

## A field that is only read

A reader often keeps the slice that it gets: `b.in = in`. In Go the two are one memory, and the model has two copies, so this is an error unless go2lean knows that the copies stay equal. With `//lean:reads` on the field it checks that:

```go
type bitReader struct {
	in  []byte //lean:reads
	off uint
}

//lean:requires b != nil
//lean:ensures b != nil && len(b.in) == len(in)
func (b *bitReader) init(in []byte) {
	b.in = in
	b.off = uint(len(in))
}
```

- **Nothing writes the elements through the field.**
  Reads are permitted: `b.in[i]`, `len`, `range`, a part of it with a new name (`v := b.in[i:]`), an argument of a function that only reads it, and the source of `copy` and `append`.
  These are errors: a write (`b.in[0] = 1`, `clear(b.in)`, `append(b.in, 1)`), a store of the slice in another place, and a return of it.
  So is the address of an element, except in a new local pointer that the function only reads through (`p := &b.in[0]`).
- **Nothing writes them through another name while the field can be read.** `r.init(src); src[0] = 1; r.next()` is an error. After the last read of `r`, a write of `src` is permitted. The caller of `init` has the same check, and so has a copy of the struct, a struct that holds it, and a slice of them.
- **In a `//lean:trusted` function**, the body can give the field, an address in it, or the struct to assembly. The line is then a promise: no call of the assembly writes the elements. Go code in the body can read an element through such an address, also at an offset (`*(*byte)(unsafe.Add(unsafe.Pointer(&b.in[0]), i))`). A write is an error, and so is a store of the address in a variable.

The field must be a slice of numbers or booleans, with a name that is not exported. go2lean follows it only in its package, so these are errors too:

- a method that an interface can call, or a function literal that is used as a value, if it puts the memory of a parameter in the field of another one, and an exported function that gives back a value with that memory: make it a method that is not exported, or copy the slice there;
- a use in another package of an exported function that puts the memory of a parameter in the field of another one, as `Reset(in)` does. Code that go2lean does not translate can use it, but must not call a function that reads the field and writes the same slice through another parameter: no contract holds for two parameters that share memory that the call writes;
- a value with such a field in an interface, a channel, a `go` or `defer` statement, a function literal, a type argument, a panic, or a call of the library, and a conversion of it to a type with other fields;
- a variable of the package that shares memory with the field;
- a package with `//lean:system` or `//lean:heap`.

A copy of a pointer to the struct (`s.br = br`) has the usual rules: the line is about the elements, and not about the struct.

## Function values

A function type `func(A, B) C` is `Option (A → B → GoM C)`:
`none` is nil, `some g` is a function `g` of Lean that can panic, and a call of nil panics (see "Nil").
A function with no parameters takes a `Unit`.
A function literal `func(x int) int { … }` is a Lean `fun`, with the same translation of its body as a function has (`return`, loops with `//lean:decreases`, and the other statements).
A named function of the package can be used as a value, if it does not write a slice or pointer parameter and is not generic.
So can a function of another package of the program (`treemap.NewWith(utils.IntComparator)`), if it is also not variadic: go2lean reads it as the literal that calls it, `func(x1, x2 any) int { return utils.IntComparator(x1, x2) }`, so the errors speak of a function literal.
A function value can be a parameter, a result, a local variable and a field of a struct (see "Function values in structs" below).
A package-level variable can hold a function literal that uses no `//lean:heap` node and calls no function of the package. It cannot hold a function or a method of the package (`var h = each`, also in a slice, a map or a struct): the model has these variables before the functions, and the checks of `//lean:trusted` code do not follow a call of the variable (issue #1377).
It cannot be an element of a slice, a map, an array or a pointer.

**Variables around a function literal.** Lean has no variable that two functions share, so a function literal has the *value* of each variable that it uses from the code around it, at the time that the literal is made. This is the same as Go if nothing changes the variable while the literal can still run. In these cases it is not the same, or the copy would lose a write:

- the literal changes a variable of the code around it (`n++` of a counter, or `a[i] = v`): Go shares the variable, and the model does not;
- the code changes a variable that the literal uses, after the literal is made: later in the text, or in the same loop. This includes a recursive function literal (`var f func(int) int; f = func … f(…)`), because `f` is assigned after the literal that uses it.
  The literal of `x := sort.Search(n, func(i int) bool { … })` is not one: it runs only during the call.
  So only a write in the same statement is an error (`k = sort.Search(n, …)` with a literal that reads `k`);
- the literal writes one of its own parameters that is a slice, a map or a pointer, or returns a slice, a map or a pointer that it did not make: the memory would be shared with the code around it, as in "Shared memory" above;
- the literal uses a loop variable in a module with Go before 1.22 (in Go 1.22 and later, each iteration has its own variable, so the literal can use it).

**Literals that the function only calls (issue #928).**
In the cases above, go2lean makes a function of its own of the literal, if the function that has the literal does nothing with it but call it:
`add := func(x int) { total += x }` in `Sum` becomes `func Sum_add(total *int, x int)`, and `add(3)` becomes `Sum_add(&total, 3)`.
A variable that something changes goes by its address, and the others by value.
That is the same program in Go, and the rules of "Shared memory" above apply to it as if you had written it, so some literals are still an error (two names for one memory in a call, for example, or a literal that appends to a parameter of the function).
The name of the new function is the function, or the type and the method (`T_M_name`), and the name of the variable.

```go
func (d *DAG) Walk(start string, n int) map[string]bool {
	seen := make(map[string]bool)
	var visit func(string, int)
	//lean:requires d != nil && k >= 0 && seen != nil && len(seen) <= 1000-k
	//lean:ensures len(seen) <= old(len(seen)) + k
	//lean:decreases k
	visit = func(name string, k int) {
		if k == 0 || seen[name] {
			return
		}
		seen[name] = true
		visit(d.Next[name], k-1)
	}
	visit(start, n)
	return seen
}
```

- The literal can have a contract, in the comment directly before the statement that sets it:
  `//lean:requires`, `//lean:ensures` and `//lean:decreases` (which a recursive literal needs).
  The names in the contract mean what they mean in the code around the literal, except that the parameters and named results of the literal come first.
  So it can name each variable that the function around it has there, also one that the literal does not use: the new function gets that variable too.
  `old(total)` is the value at the call. It can also name a local constant of a basic type.
  The proof of a function that calls the literal knows only this contract.
  See `examples/closures`.
- **A literal that is an argument (issue #1750).**
  In `t.Each(func(x int) { n += x })`, go2lean makes a copy of `Each` for the literal: the models are `F_EachWith` (the copy, without the function parameter and with `n *int`) and `F_EachFunc` (the literal).
  The called function must be a function or a method of the same package that is not generic, not variadic, and has no `//lean:trusted`, `//lean:may_panic`, `//lean:on_panic`, `//lean:may_block` or `//lean:weak` line.
  If it is in another file and uses an import that the file of the call does not have, the copy has that import, unless the name means something else there.
  A `//lean:` line of the function that names an import (`math.MaxInt64`) needs the same import in the file of the call.
  The two files must have the same Go version (`//go:build go1.21` gives a file its own).
  It can only call the parameter, or give it to itself or to another such function.
  The copy has the `//lean:` lines of the called function, except those that name the parameter.
  The lines directly before the statement are the contract of the literal, and the ones with `callee` are about the copy, which has a proof of its own:

  ```go
  total := 0
  //lean:callee requires total == 0 && 0 <= n && n <= 100
  //lean:callee ensures total == 10*n
  //lean:callee invariant total == 10*i && i <= n
  //lean:requires 0 <= total && total <= 1000
  //lean:ensures total == old(total) + 10 && result
  Times(n, func(int) bool { total += 10; return true })
  ```

  They can name the parameters and variables of the called function, and the variables around the literal.
  If the literal or its contract uses a variable `x`, and the called function has an `x` too, then `x` is the variable around the literal, and the one of the called function is `xIn`.
  `invariant` and `decreases` go to the loop of the called function, which must have only one.
  It stays an error for two literals in one call, a call in the head of a loop if the literal uses a variable of that loop, and a called function with a literal, a label, a `defer` or a `go` statement in it.
- The model of a literal says that the address of each variable that it changes is not nil, in its contract and in the invariants of its loops. You cannot write this, and need not.
- It stays an error if the literal is passed in another way, stored, returned, deferred (other than one that calls `recover`: see "Recover"), started with `go`, compared, or set two times; if a call can run before the literal is set; if a call is `f(g())` with more than one value; if a name that the literal uses means something else at a call; if the literal or its contract uses a type that the function declares, or a local constant with no text outside the function (a float, a named type, or a type such as `int` that the package declares again); if a contract calls the literal by its name; if a contract names a variable `result` around a literal that has a result; in a `//lean:trusted` function; and in a function with a `goto` if the variable is declared before it is set (`var f func(); f = func() { … }`), because the `goto` can pass over the second statement.
- `run-diff` and `refute` do not call the new function by itself. They call the function that has it.

A function value never writes its arguments in the model, so a named function that writes a slice parameter is rejected as a value.

**A function value that panics (issue #1374).**
A `//lean:trusted` function can run a function value, recover the value of its panic, and write the memory.
So a function literal that can panic with the memory of a variable of the code around it (`func() { panic(b) }`), or of a parameter of its own, is an error, also with a part of it (`panic(b[:1])`) or in a function that the literal calls.
So is a method value, or a named function used as a value, that can panic with the memory of its receiver or of an argument.
Panic with a copy, a number or a string.

**The memory of a package-level variable (issue #1351).**
A package-level variable that no code writes is a constant of the model.
A `//lean:trusted` function, or code that is left out of the model, can give a function value that writes its arguments, and go2lean does not see it.
So a call that gives the memory of such a variable to a function value is an error (`func each(f func([]byte)) { f(table[:]) }`), also through a local variable, a field, a function of the program, or a library function that gives `f` the elements.
There is one exception: the function value is a parameter, and go2lean translates each caller.
Then the calls decide, so an unexported `each` that only gets literals and named functions is fine.
For another one, give the function value a copy (`f(slices.Clone(table))`) or a number (`f(table[0])`).

**An error in a package-level variable (issue #1439).**
The model of an error is a value. So code that is left out of the model must not give a variable that changes an error that shares memory with other code, if the variable is an `error` or has one in it: after `last = E{b}`, a write to `b` changes `last.Error()` in Go.
A new error is accepted: `errors.New(s)`, `&E{n}`, `E{slices.Clone(b)}`.
An error that go2lean does not know (`last = err`) is accepted only if the program has no error type with a slice, a map or a pointer in it, and none that is a pointer to a struct with a field.

**A string of a slice in code that is left out (issue #1535).**
A string of the model has no memory.
So code that is left out of the model must not give a package-level variable that changes a string that `unsafe` makes of a slice: `last = unsafe.String(&b[0], len(b))`, `last = *(*string)(unsafe.Pointer(&b))`.
This holds also if a helper gives the string back, or if a function with a contract sets the variable.
A function with no Go body, as one in assembly, counts as one that makes such a string if it has a string in a result, or behind a pointer that it gets (issue #1790), also if it has `//lean:trusted`.
If go2lean loses such a string, for example in a field behind a pointer, each variable that changes and that can hold a string is an error.
The same holds if another package of the program loses one, and code that is left out uses something of that package that can give a string (`x.Set(b); last = x.Get()`), or calls `recover`, and if a package of the module that imports this one makes such a string and names something of this one that takes a string (issue #1532).
A call through an interface counts as a call of each method with that name in the program, also of a type that another package does not export, and `Method`, `MethodByName` and `Methods` of package `reflect` as a use of every method (issue #1794).
An initial value counts as such code (`var s = unsafe.String(&b[0], 1)`, issue #1752).
A package of the module that has a method that gives such a string must not call something of this one that takes an interface, which can run the method.
Accepted: a string that the code only reads (`strconv.Atoi(unsafe.String(&b[0], len(b)))`), and a string of a new slice that stays in the function.
Else make a new string: `string(b)`, `strings.Clone(s)`.

**The memory of a node in code that is left out (issue #1434).**
The model has no function that nothing with a contract uses and that go2lean cannot translate or need not.
If a package-level variable that changes can reach a `//lean:heap` node, such a function must not give a slice, a map or a place of a node a second name:
`top = &node{b: b}`, `p.b = b`, `return p.b`, `return &p.n`, `*p = *q`.
Else a write through `b` would change the node in Go and not in the model.
A conversion of the node to or from another type, and a node in `reflect`, are errors too.
So is a copy of a value that has a node with a slice or a map in it, since the two nodes have one memory (issue #1763): `c := a` for a node, a struct or an array with a node, `a[1] = a[0]`, `for _, v := range nodes`, `append` to a slice of nodes, and a call of a generic function with such a slice (`slices.Clone(nodes)`).
`v, ok := m[k]`, `[1]T(s)` for a slice `s`, `x.(T)`, and `errors.As` with a pointer to such a value copy too.
If generic code of the package has an instance with such a value, each of these is an error for a type parameter too (`c := v` for a `v` of type `T`).
A method with a value receiver gets a copy at each call, so it must not give the address of the receiver away, nor return the receiver.
A literal, the result of a call, and a pointer to a node are fine.
Give the node a copy (`slices.Clone(b)`, `append([]byte(nil), b...)`).
A call that only reads the elements (`bytes.Equal(p.b, q.b)`) and `copy` are accepted, if the elements hold no memory.
The same holds for the initial value of a package-level variable, whether something with a contract uses it or not (`var n = &node{b: buf}`, issue #1752).

**A node that another package gives memory (issue #1532).**
The same rule holds for each package of the module that imports the one with the variable, directly or not, also for its translated code:
after `k.Set(&k.Node{B: b})`, a call `k.F(b)` gives the package the same memory twice, and no contract of `k` holds for it.
The error is in the package with the variable and names the place in the other one.
A helper of the other package that gets the node in a type parameter or an `any` has the check too (`func clone[T any](p *T) *T`).
go2lean does not look at test files, and does not see a caller out of the module: see `docs/trust.md` for what such a caller must ensure.

**A node with two types (issue #1730).**
A conversion that gives a `*T` of a marked type `T` from a pointer to another type with the same fields, `(*b)(p)`, is an error at the type `b`, also if the code with the conversion is left out of the model.
The model has a store for each marked type, so a `*a` and a `*b` are never one node.
If the first type has no mark, it is an error only if another place can have these fields too: a node of another marked type, or a part of a node or of a package-level variable (`(*b)(&p.in)`, `(*b)(&p.list[0])`).
If `T` is a marked type of another package of the program, the error is at the `package` clause of the file with the conversion.
A package that has the other place, and that imports a package with such a conversion, gets the error at its own `package` clause.
A conversion to a pointer to a type with no mark, `(*alias)(p)`, is permitted there. Do not give a function the node and that pointer: a pointer to a type with no mark is a value in the model, as for two such pointers to one value.
The same is true for a slice and a node that you make from an element of it, `f(xs, (*b)(&xs[0]))`.

A `panic` gives its value away too (issue #1363): a `//lean:trusted` function can recover it and write its memory.
So a `panic` with the memory of such a variable is an error (`panic(table)`), also through the same places, and whoever the callers are.
The code that recovers a function can call it, so a `panic` with a function that uses the variable is an error too (`panic(func() []byte { return table })`), also in a struct, a map or an interface.
Panic with a copy, a number or a string. An error that a function of the standard library gives is fine (`_, err := strconv.Atoi(names[0])`, then `panic(err)`) if go2lean knows that the function keeps no argument, and the argument holds no error and no value of the program.
The error of another function can have the memory of an argument, as that of `net.DialUDP` has the address.
If a function of the program gives that error on, go2lean does not see that it is one of the library, and `panic(err)` is an error.

**Function values in structs (issue #91).**
A field of a function type `func(A) B` is a field of type `Option (A → GoM B)`:
`none` is nil (see "Nil"). It needs no heap.
The struct can be set in a literal (`Op{Name: "d", Apply: double}`, also without keys) and by an assignment (`o.Apply = func(x int) int { … }`, `p.op.Apply = f` through a pointer), and `o.Apply(x)` calls the field, also through a pointer, an element or a field of a field.
The struct is a value: a copy of it has the same functions.
A struct with a function in it can be in a slice, in a map value and in another struct.

- Lean has no `Repr` and no `DecidableEq` for a function.
  So a structure with a function field derives only `Inhabited`, and so does each structure that holds one (in a field, a slice, a map or a pointer).
  Go cannot compare such a struct either (`==`, a map key, `comparable`), so the Go type checker rejects those uses before go2lean sees them.
  `run-diff` cannot make or print a value of such a type, so it skips a function with one as a parameter or a result.
- The zero value of a function field is nil (`none`), and a call of it panics with "call of a nil function", as a call of a nil function panics in Go. `Op{Apply: nil}` is the same. `o.Apply == nil` and `o.Apply != nil` work (issue #241, see "Nil").
- A method value `x.M` (in a field or anywhere a function value can be) is a function that calls `M` on the value of `x` at the time the method value is made, as in Go. go2lean permits a method of the package with a value receiver.
  A method with a pointer receiver (`c.Inc` with `func (c *Counter) Inc`) is an error: the method can write through the pointer, and the model gives the function a copy.
  One form works for the callers that have no callback (issue #1935): a function of the package with `if f != nil { f = c.drop }` for its parameter `f`, where the call gives the literal `nil` for `f`.
  The model then has a copy of the function for these calls, `WithNil` for `With`, where `f` is a variable that is nil and the `if` is not there.
  The code can assign `f` only in an `if f != nil` with no `else` and no other condition, and cannot take `&f`.
  The function is not a method, is not variadic and has no `//lean:` lines, and no local variable is used only in such an `if`.
  A contract for the function itself, or a call with another value for `f`, is still an error.
  So is a call that gives `nil` for two such parameters: only the first one gets this.
  A method with a value receiver on a pointer (`p.get` with `p *T`) copies `*p` when the method value is made, so it panics there if `p` is nil, as in Go (issue #345).
  If the receiver has slices, maps or pointers in it, the method reads their memory when it is called; so, as for a variable that a function literal uses, the code must not change the variable of `x` after the method value is made, and a use of `x` there counts as a use in a function literal for the checks of copies.
- A function value that lives on. A function literal or a method value has the values of the variables that it uses when it is made, and Go reads the memory behind them (the elements of a slice, a map, the value that a pointer points to) when it is called.
  In a struct, the function can live on after the function that made it returns, and then the caller can write that memory.
  So a function value that holds the memory of a parameter or of a variable of the package is an error when it goes to a place that lives on: a store into a field, an element or a map entry behind a parameter or a variable of the package (`b.op = Op{Apply: func(i int) int { return a[i] }}` with `a []int` a parameter), or an argument of a call that keeps it (a function of the package that stores its parameter, a function value, or a method of an interface).
  A function value that holds only new memory (a local slice made in the function, an `int`) can go anywhere.
  A store of a function parameter (`m.Step = f`) is not an error: the summary of the function says that it keeps `f`, and each caller is checked.
  A struct with a function that holds the memory of an argument, returned from a call, is an error as for a function value (see "Summaries of functions").
**Function values in slices, arrays and maps (issue #45).**
An element of a slice or an array, or the value of a map, can be a function value (`[]func(int) int`, `map[string]func(int) int`), and a call can read it in place (`fs[i](x)`, `ops[name](x)`).
The rules of a function in a struct hold: the type has no `Repr` and no `DecidableEq`; the zero value is the nil function, which panics when it is called (the element of `make([]func(int) int, n)`, and `ops[name]` of a name that the map does not have, as in Go; the Lean instance `instInhabitedGoFunc` makes `default` of a function type the nil function); and a function value that holds the memory of a parameter is an error when it goes into a slice or a map that lives on (`m["a"] = func() int { return a[0] }` with the parameters `m` and `a`).
A contract cannot read an element of such a slice or map.
A proof of a function that calls an element of a literal computes the element first:
`GoMap.get?_ofList` gives the value of a key of a map literal (`examples/funcfields`).
A function value behind a pointer (`*func(int) int`) is still an error.

- A contract can call a field of a function type of a parameter or of the result, as it calls a function parameter:
  `o.Apply(x)` is the value of the call, and `returns(o.Apply(x))` says that it does not panic.
  The proof stub has a hypothesis for each field of a function type of a struct parameter (`have h_o_Apply := …`), and `go_verify` instantiates a `forall y int :: returns(o.Apply(y))` at the arguments of the calls.
  See `examples/funcfields`.

**sort.Slice.** `sort.Slice(a, less)` calls `less(i, j)` with two indexes, and `less` reads the slice that the sort changes.
The model sorts with a function of two *elements*, so the translator permits only a `less` that reads the slice as `a[i]` and `a[j]` and uses `i` and `j` for nothing else (not `len(a)`, not another slice `b[i]`, not `a[i+1]`).
Then `less(i, j)` is a function of the elements `a[i]` and `a[j]`, and `a[i]` becomes the first element in the Lean function.
`less` must be a function literal in the call.

**sort.Sort and sort.Stable.** `sort.Interface` is an interface of another package. So `sort.Sort` and `sort.Stable` take one form only: a named slice type `T` of the package, with the three methods with a value receiver in the standard form, and the call `sort.Sort(T(x))` with a slice variable `x`:

```go
type byAge []Person

func (a byAge) Len() int           { return len(a) }
func (a byAge) Swap(i, j int)      { a[i], a[j] = a[j], a[i] }
func (a byAge) Less(i, j int) bool { return a[i].Age < a[j].Age }

sort.Sort(byAge(people))
```

`Len` must be `return len(a)` and `Swap` must swap the two elements (the indexes can be in either order).
Then the sort is a sort of the elements, and the call is the model of `sort.Slice` with the body of `Less` as the less function.
`Less` has the same rule as the less function of `sort.Slice`: it reads the slice only as `a[i]` and `a[j]`, and uses `i` and `j` for nothing else.
The type and its methods are translated as for any named type (see "Named types"), so the code can also use the type and call its methods.
The argument can also be `sort.IntSlice(x)` or `sort.StringSlice(x)` (the less function is `<`, `Std.cmpLess`), and `sort.Reverse` of any of these (the less function with its arguments swapped, `Std.revLess`).
`sort.IsSorted` takes the same arguments and is the model of `sort.SliceIsSorted` with the less function; it does not write `x`.
`sort.Float64Slice` (its `Less` orders NaN), `sort.Reverse` outside these calls, a struct that implements `sort.Interface`, a pointer receiver, and an argument that is not a variable are errors.
The call writes `x`, as `sort.Slice` does.
See `examples/funcs`.

**The models.**

- A spec needs `(f x).Returns` for each argument that Go can use.
  The sort models check every pair of elements, including self-comparisons.
  Go might skip a pair that panics. In that case the model leaves open whether the sort panics or returns a permutation.
  So a function with `//lean:may_panic` can sort with a function that panics for some pairs: a proof knows only that the result is a permutation, if the sort returns.
  With `//lean:on_panic` and a deferred `recover`, the contract or the code can see the slice after a panic in the sort, and the model does not know it.
  So the following sorts are errors there (#668):
  `sort.Slice`, `sort.SliceStable`, `slices.SortFunc`, `slices.SortStableFunc`, `slices.SortedFunc`, `slices.SortedStableFunc`, and `sort.Sort` and `sort.Stable` with a `Less` method of the package.
  This restriction also applies through calls, methods, interfaces, function variables, formatting and package boundaries.
  Sorts without callbacks and `sort.Sort` on `sort.IntSlice`, `sort.StringSlice` and their reversals remain available.
- The sort functions give a permutation of the slice.
  If `less` is a strict weak order (`Std.IsSWO`: asymmetric, and "not less" is transitive), the result is sorted: no element is less than an element before it.
  `sort.SliceStable` and `slices.SortStableFunc` also keep the order of equal elements.
  `sort.Slice` and `slices.SortFunc` give a sorted permutation, but the order of equal elements is not known to the proofs.
  If `less` is not a strict weak order (`<` on floats with a NaN, or `1 < 2`, `2 < 3`, `3 < 1`), a proof knows only that the result of each sort is a permutation, also for the stable ones: it depends on the pairs that Go compares (#1743).
  The model is a stable sort. Go's sort is insertion sort for at most 12 elements, which is stable, so `run-diff` agrees with the model on small inputs; for more elements with equal elements, Go can give another order.
- `sort.Search(n, f)` is the binary search of Go, with its probes, so the result is the same as Go's also for an `f` that is not false and then true. If `f` is false and then true on 0 to `n - 1`, the result is the first index where `f` is true, or `n`.
- `slices.IndexFunc` and `slices.ContainsFunc` give the first index where `f` is true, or -1. `slices.DeleteFunc` calls the function on each element and gives the elements where it is false. Like `slices.Delete` it moves elements in the memory of its argument, so the caller must write `v = slices.DeleteFunc(v, f)` with a local variable `v`, not a slice parameter.
- `slices.MaxFunc`, `MinFunc`, `IsSortedFunc`, `EqualFunc`, `CompareFunc`, `CompactFunc` and `BinarySearchFunc` call the function on the same arguments, in the same order, as Go.
  The result of `MaxFunc` or `MinFunc` is an element of the slice, so if it has a slice or a map in it, a write through one of the two names is an error, as for `o := s[i]` (issue #1024).
  Their specs state the result with the values of the calls.
  A fact about order also needs the comparison to be a strict weak order:
  `cmp(x, y) < 0` for `MinFunc` and `IsSortedFunc`, and `cmp(x, y) > 0` for `MaxFunc`; for `cmp.Compare` of a key, `go_verify` proves it.
  `MaxFunc` and `MinFunc` panic for an empty slice.
  `CompareFunc` gives the first value of `cmp` that is not 0, as Go does, so it is from -1 to 1 only if `cmp` is.
  `BinarySearchFunc` is the loop of `sort.Search`; if the elements where `cmp` is less than 0 come first, they are the elements before the index.
  `CompactFunc` keeps the first element and each element where `eq` with the element before it is false; like `slices.Compact` the caller must write `v = slices.CompactFunc(v, eq)`.
- `sort.SliceIsSorted(a, less)` has the rule of `sort.Slice` for `less`, and calls it as `slices.IsSortedFunc` calls `cmp`. `sort.Find(n, cmp)` is the loop of `sort.Search` with `cmp(i) <= 0`; if `cmp` is more than 0 and then not, the index is the first where it is not more than 0, and the flag says if `cmp` is 0 there.

- The `strings` functions that take a function of a rune read the runes of the string as `for i, c := range s` does: a byte that is not valid UTF-8 is the rune U+FFFD, one byte wide.
  `strings.IndexFunc` gives the byte index of the first rune where the function is true, or -1, and stops there.
  `strings.LastIndexFunc` reads from the end with `utf8.DecodeLastRuneInString`; for a string that is not valid UTF-8 the runes can be different from those of `range` (`Strings.lastRunes`).
  `strings.TrimLeftFunc` removes the runes where the function is true from the start, `strings.TrimRightFunc` from the end, and `strings.TrimFunc` both.
  `strings.Map` calls the mapping on each rune and drops the runes with a negative value; a value that is not a rune gives U+FFFD.
  `strings.FieldsFunc` splits at the runes where the function is true and gives no empty field.
  The spec of each needs `∀ c, (f c).Returns` (in a contract: `forall c rune :: returns(f(c))`) for the function that it calls; the function of a literal that has no division, no index and no call that can panic returns for each rune, and `go_verify` proves it.
  `strings.Map` also needs `4 * len(s) < 2^63`, because the model panics for a longer result (Go runs out of memory first).

A contract can call a function parameter. See [contracts.md](contracts.md). See `examples/funcs` and `examples/strfuncs`.

**What a proof cannot use.** A contract cannot say what a function that is a result gives, so the proof of the code that calls `Adder(3)(x)` sees only that a value is given (a call of a function that a call gave has no spec).
The same is true of the result of a function literal that is called where it is made: the postcondition of the enclosing function cannot use what the literal returns.
Put the code in a function with a contract, and call it.

## Variadic functions

The `...` parameter of `func f(xs ...T)` is a parameter of type `Slice T` in the model, as `xs` has the type `[]T` in Go.
A call with separate arguments, `f(a, b)`, gives the parameter a new slice of them (`Slice.ofList [a, b]`), and `f()` gives it an empty slice (in Go, a nil slice: the model has no nil slice that is different from an empty slice).
A call `f(s...)` gives it `s`, and `f(s[i:j]...)` gives it that part of `s`, so it is the same as a call of a function with a slice parameter: if `f` writes `xs`, the caller sees the writes in `s`, and `f(s...)` follows the rules of "Shared memory".
If `f` writes `xs` and the call has separate arguments, the model drops the new value of the slice, because no variable of the caller has it.
The same is true for an append function on its `...` parameter (`return append(xs, v)`): the result of `f(a, b)` can be assigned to any variable, but `s = f(s...)` must assign to the same variable.
A contract uses `xs` as a slice: `len(xs)` and `xs[i]`.

## Named types

A type declaration `type T U` is translated when `U` is a basic type, a slice, an array, a map or a function:
`type ID string`, `type Kind uint8`, `type IDs []string`, `type M map[string]int`, `type Grid [3]int`, `type Op func(int) int`.
In Lean the type is an abbreviation (`abbrev ID := GoString`, `abbrev Op := (Int64 → GoM Int64)`), so a value of the type has the operations, the comparisons and the zero value of its underlying type.
The type has no instance of its own: the model does not keep `ID` and `string` apart, and the translator checks the types of Go.

- **Names that the model uses itself** (issues #390, #549).
  The model of a package is in `namespace p`, where Lean reads a name as `p.<name>` before the library, so a Go name that is also a name that the generated code writes without a qualifier would hide it: a function `get` hides the `get` of the state monad in `(← get).trace`, a type `Int64` would make every `int` of the model an `int8`, and a function `errorsNew` would be called for `errors.New`.
  A Go name in this list (`translate.LeanReservedNames`: the types of the prelude and of the library such as `Int64`, `Slice`, `Option`, `GoM`; and `get`, `set`, `modify`, `pure`, `some`, `none`, `max`, `min`, `conv`, `errorsNew`, `errorf`, ...) has a prime in Lean, for a type, a function, a variable, a constant, a field, a parameter and a type parameter:
  `get'`, `Int64'`, `(max' : Int64)`. The names that are only the first part of a dotted name (`Strings`, `Bytes`, `List`, `Std`) and `String` (the generated code writes `GoString`) are not changed:
  Lean falls back to the library for a dotted name that the package does not have.
  A directory or a package with such a name is another thing, because its namespace would hide the library:
  `Exec`, `Strconv`, `Io` or `List` in the path of a package gets a trailing `_` in the namespace (`foo/Exec` is `foo.Exec_`).
  A proof that names such a function writes the prime (`get'.spec`); contracts name the Go name as before.
  `true` and `false` are in the list too, as Go lets a program declare them (issue #1831).
  A field with the name `Err`, `get`, `set`, `modify`, `max`, `min` or `done` keeps its name.
  A parameter or a local with the name of a binder that the translator makes in a write through a pointer or a slice element (`s0`, `s1`, ...) gets a suffix (`s0_1`), as any other name that is used twice.
  `TestLeanReservedNames` finds each name that the models of this repository write without a qualifier and that Lean reads as a name of the library, and fails if it is not in the list.
- **Methods** have the name `T.M` and the receiver as the first parameter.
  A method with a value receiver of a slice or map type that writes the slice or the map returns it, as a function does, and the caller takes it back (`func (c Counts) Inc(k string) { c[k]++ }`).
  A method with a pointer receiver works as for a struct:
  `p := new(Total); p.Add(3)`. A method on a variable (`var t Total; t.Add(3)`) takes the address of the variable and is an error, as for a struct.
  The name of a method that starts with a lower case letter has a prime in Lean (`ID.get'`), so that it is not read as an operation of the library (`x.get i`).
  A method with the name of a type of its package (`func (l *List) Iter() Iter`) has a prime too (`List.Iter'`): in `def List.Iter`, Lean reads `Iter` as the function itself.
  A method with a name that go2lean or Lean makes in the namespace of the type has a prime too (issue #107):
  `isNil` and `nil` of an interface, `chainLength`, `chainLength_none`, `chainLength_some`, `chainLength_elem` and `chainLength_elem_ptr` of a struct with a pointer to itself or a slice of itself, `errType_name`, `errType_error`, `errType_unwrap` and `errType_ok` of an error type, and `mk`, `rec`, `recOn`, `casesOn`, `noConfusion`, `noConfusionType`, `ctorIdx`, `ctorElim`, `ctorElimType`, `below` and `brecOn` of any struct or interface (`Node.chainLength'`).
  In a method of `T` and in `structure T`, Lean reads a name that is also a field or a method of `T` as that field or method, so the name of a type, a function or a variable of the package that is also a field or a method of `T` is the full name there (`Test.Pkg.Pos` for a field `Pos Pos`, `Test.Pkg.Done` for a function `Done` and a method `T.Done`), as is a name that go2lean or Lean makes for `T` (`madenames.chainLength` for a function `chainLength` in a method of a list `Node`).
  The same holds for the name of a struct in the dispatch of an interface (`def Shape.Grow (x : Shape) (a0 : Test.Pkg.Sq)`), where `Sq` is a case of `Shape`.
- **Conversions** between the type and its underlying type (`ID(s)`, `string(id)`, `Kind(i)`, `int(k)`, `IDs(a)`) are the conversions of Go: the same value, and for integers the value modulo 2^n.
- **Constants** of the type, such as `const (Red Color = iota; Green; Blue)`, are folded where they are used, as other constants are, and `switch c { case Red: … }` and `c == Blue` are comparisons of integers.
- **Contracts** use the type as its underlying type:
  `len(s)`, `s[i]`, `m[k]`, `int(c)`, and the constants.
  A contract can convert between a named type and its underlying basic type (issue #113):
  `string(p)` and `Progress(s)` for `type Progress string`, and the same for `bool` and the integer types.
  For a string or a `bool` the value is the same, because the type is an abbreviation; for integers it is a conversion that holds each value, as between other integer types.
  A conversion between two named types of `string` (`HealthStatusCode(string(p))`) is the same value too.
  A conversion that changes the value, such as `string(r)` of a rune, is an error.
- A struct with a blank field (`_ int`) is an error (issue #341): a positional literal sets the field, and Go does not compare it with `==`, so a field of the model would give a wrong `==`. In a concurrent program such a struct is accepted (padding is common there), and a comparison of two of them, or of values that hold them, is an error (issue #1141).
- In `any`, a named type is a case of its own, so `any(Red)` is not `any(uint8(0))` (see "Any and type assertions").
- A struct field can have the type, and an interface of the package cannot be in a struct or in a named type (see below).
- **Functions.** A value of a named type of a function is a function value (see "Function values"): a call `o(x)`, `nil` (a function that panics when it is called), a conversion `Op(f)` and back, a field, and methods with a value receiver (`func (o Op) Apply(x int) int { return o(x) }`).
  A method with a pointer receiver is an error, as is a function value behind a pointer, and so is `o == nil`.
  Such a type has no case in `any`.

- **Generic named types** of a slice, a map or a function (`type List[T any] []T`, `type Mapper[K comparable, V any] map[K]V`, `type Pred[T any] func(T) bool`), and their methods, are translated once for all the type arguments, as a generic struct is:
  `abbrev Mapper (K V : Type) [Inhabited K] [DecidableEq K] [Inhabited V] := GoMap K V`.
  A package can use the generic named types of another package of the module.
  The constraint of each type parameter must be `any`, `comparable` or `cmp.Ordered`.
  An instance has the rules of the type that it names and those of a type argument:
  `Mapper[string, *T]` is a map of pointers, a key of `Mapper` cannot have a float, an interface or a pointer in it (other than to a `//lean:heap` type), and `Mapper[string, [2]int]` is an error, because the generic code would give a zero value with no elements.
  These are errors: a type parameter that is not a part of the underlying type (`type IDs[T any] []int`: Lean unfolds the abbreviation, and cannot find `T`), a generic named type of an array or of a basic type, a value of one in an `any`, an `error` or an interface, and `sort.Sort` of one.

A named type of a pointer or a channel is an error. A local named string with an `Error() string` method can be used as an `error` or boxed in `any`. Other named types with an `Error` method require a struct payload to enter either interface. The sum type of an interface defined in the package has a case for each implementing struct.

## Nil

`nil` is the zero value of a pointer (`none`), a map (the nil map, with `m == nil`), an error (`none`), an interface of the package (`I.nil`) and `any` (`GoAny.nil`).
`x == nil` and `x != nil` work for each of these.
An assignment of two or more values can have `nil` (`n, p = 0, nil`).
A nil slice is an empty slice in the model, and the model does not have a nil slice that is different from an empty slice, so `s == nil` for a slice is exact only where the code shows what an empty `s` is, and is an input elsewhere (see "A slice and nil" below).
A function value is an `Option` of a Lean function (`Option (A → GoM B)`, issue #241): nil is `none`, `f == nil` is `f.isNone`, `f != nil` is `f.isSome`, and a call `f(x)` is `GoFunc.call1 f x` (`call0` to `call4` for the number of parameters), which panics with "call of a nil function" if `f` is `none`, after Go has evaluated the arguments, as Go does.
A function literal, a function of the package and a method value are `some g`.
The zero value of a variable, a field, an element of `make([]func(), n)` and the value of a missing key of a map is `none`, so `m[k] == nil` is true for a missing key and for a key whose value is nil, as in Go.
A library model takes the Lean function (`GoFunc.get f`: it panics, when called, if `f` is `none`).
A contract reads `f == nil` as `f.isNone = true`, and `returns(f(x))` is false for a nil `f`.
Two functions cannot be compared in Go, so the model has no equality of function values.
A nil channel is an error too. A nil `*T` in an `error` is still an error (see "Errors"), and a nil channel is an error too.

**A slice and nil (issue #928).** Go has two empty slices: nil, and one that is not nil (`[]int{}`, `make([]int, 0)`, `s[:0]`). go2lean follows the values that a function gives to its local variables and its results:

- if each value is nil or has an element whenever it is not nil (`nil`, `var s []int`, a literal with elements, `append(s, x)`, `make` with a constant length above 0, `append(s, t...)` of such an `s`, and the result of `FindIndex`, `FindStringIndex`, `FindSubmatch`, `FindSubmatchIndex`, `FindStringSubmatch` and `FindStringSubmatchIndex` of a `*regexp.Regexp`), `s == nil` is `len(s) == 0`;
- if no value is nil (each literal, `make`, `append(s, x)`, and a part `s[i:j]` of such an `s`), `s == nil` is false.

A conversion (`IDs(s)`, `[]int(nil)`) keeps the fact, and a call of a function of the package has the fact of its `return`s, so `if keep(a) == nil` works.
In all other cases an empty `s` can be nil or not, and the comparison is an input (issue #948, see "The world of the inputs"): a parameter, a field, an element, the value of a `range` or of a map, a variable whose address the program takes, a variable that gets values of both kinds, and the result of a function value, an interface method, a `//lean:trusted` function, or a function of another package or of the library.
`Std.sliceIsNil s` is false for a slice with an element, and for an empty one a value that no proof knows, new at each comparison.
So the function runs in `GoIO`, what a proof shows holds for both empty slices, and a proof cannot show that two comparisons of one slice agree.
The differential test reports such a result of an empty slice as unknown.
It is an error where the model cannot read an input: in a function literal, an `init` function, the value of a package-level variable, a method that is called through an interface, an `Error` method, and a function that calls itself.
Use `len(s) == 0` if the two empty slices are the same to the program.
A contract has the exact comparison for `result == nil` by the rule above, and each other `s == nil` in it is an error.

**`&a[0] == &b[0]` is an input too** ([#1380](https://github.com/kitproj/go2lean/issues/1380)).
Code uses it to see if two slices start at the same memory.
The model has no addresses, so `Std.sameFirst a b` gives a value that no proof knows, new at each comparison.
A proof knows one thing: if it is true, `a` and `b` have equal elements at each index that both have.
It knows nothing if it is false. An empty slice panics, as in Go.
This holds for `==` and `!=`, for slices with elements of an integer, boolean or string type, and for operands with no call.
`a` or `b` can be a `//lean:reads` field.
It is an error in the same places as `s == nil`, and in each contract.
All other comparisons of addresses of elements are errors.

## A field with no model

A struct can have a field whose type go2lean has no model for (`w io.Writer` in a struct, a map of the struct itself, or a field through which two structs contain each other).
The model of the struct then has the other fields (issue #1789).
The type of the field can also be a named type of the package that contains itself (`edges edges`, for `type edges map[string]edge` and a struct `edge` with such a field): the model does not have `edges`, and it has the struct without the field.
`gen` and `check` name the field that is left out, with the reason, and so does a comment in the model.

The code can read and write the other fields, copy the struct, and make one with a literal that has keys.
A contract can name the other fields.

Each place where Go can see the field that is left out is an error:

- the field by its name, a literal with no keys, and a contract that names it;
- `==` and `!=` of two values of the struct, a `switch` on one, and a map with such a key. Also in a contract;
- a value of the struct as an interface (`any`, `error`, an argument of `fmt`), also behind a pointer, a slice or a map, and a type assertion to the struct;
- the struct as a type argument, and a value of a generic type that has the struct as one, as a field of type `box[S]`: code that does not use this field is no error;
- a value of the struct as an argument, a receiver or a result of a `//lean:trusted` function, a function value, a method of an interface, or a function of the standard library or of another module. The model has that code only as a function of its arguments, and the field is not one of them;
- a `//lean:def` function that gets or gives one, and a call in a contract with one, other than `old` and `len`;
- a package-level variable of the struct that changes, and a `//lean:heap` node with one in it.

A `//lean:system` program can use the struct.
Its model has the fields from the Go types and does not use this structure, and it has an error of its own at each place that reads, writes, copies or compares the field (issue #1853).

The same is true for each type that has such a struct in it, and for an interface with an implementation that has one.

The model leaves out the whole struct, as for a type with no model, in these cases:

- the field is embedded, or its name is `_`;
- the type of the field has a type of `sync`, `sync/atomic` or `context`, a channel, a `//lean:heap` node or an `unsafe.Pointer` in it;
- the struct is a `//lean:heap` node, an error type, or implements an interface of the package. If only a pointer to it implements the interface, the struct keeps its other fields, as the interface holds no pointer in the model.

A field with an interface of the package (`match []matcher`) has no model either, and the model leaves it out too. The struct then does not need the interface, also if the model refuses that one. This does not hold for a field with a named type such as `type matchers []matcher`, or a function type with the interface.

`run-diff` skips a function that gets or gives such a struct, and `refute` gives the reason as an error.

## Any and type assertions

`any` (and `interface{}`) is `GoAny`, one type of the Lean library for all packages (`lean/Go2Lean/Any.lean`).
It has a case for each supported basic type (`int` and `int64` are two cases), for an error, for nil, and `named` for a named type or a struct: the import path and name of the type, and its fields.
For each such type `T`, go2lean writes `T.anyForm`: `T.anyForm.to x` is `any(x)`, `T.anyForm.of a` is `a.(T)`, and Lean proves that the assertion gives the value back.
The defined empty interface `database/sql/driver.Value` uses the same model and supported dynamic types.
A supported value enters the interface through an argument, a result, an assignment, a slice element or a conversion.
A local error type uses the error case, and a nil `error` makes a nil empty interface.

| Construct | Notes |
|---|---|
| `x.(T)` on an `any` | `T` is a supported dynamic type, `error`, or another empty interface with a model. It panics if the assertion fails. An assertion to an empty interface succeeds for every non-nil interface value. |
| `v, ok := x.(T)` on an `any` | The zero value of `T` and false if the dynamic type is not `T`. |
| `x.(I)`, `v, ok := x.(I)` on an `any`, for an interface `I` of the package | The cases of `GoAny` whose type implements `I` (with its value methods), as the case of `I`. The value can be used only if `x` is a local variable that gets only values of basic types and of this package that are not errors (see below). It is an error if a named type that is not a struct implements `I` (the sum type of `I` has no case for it). |
| `_, ok := x.(I)` on an `any`, for another interface (`fmt.Stringer`, `interface{ Area() int }`) | The same test, but the model has no type for `I`, so the value must not be used: `_` for `v`, and a case of a type switch whose value is not used. |
| `switch v := x.(type)` on an `any` | The cases are `nil`, the types above, and `default`. A case with more than one type gives `v` the type of `x`. The cases run in order. |
| `err.(T)`, `v, ok := err.(T)` and `switch e := err.(type)` on an `error` | `T` is an error type of the package (`CodeErr` or `*CodeErr`) or a supported empty interface, and `nil` is a case. An assertion tests the error itself. `errors.As` walks the chain. |
| `c, ok := err.(I)` on an `error`, for an interface `I` that an error type of the package implements | The function can only call methods of `c` and compare it with nil. See "An error as an interface" below. |
| `x == nil`, `x != nil` | |

An assertion to an interface tests the case `err` too.
An interface with only `Error() string` holds each error.
For another interface the model knows the answer for the errors that it makes (`errors.New`, `fmt.Errorf`, `errors.Join`, `*strconv.NumError`, `*exec.ExitError`) and for the error types of the package.
For an error of another type, such as one that an importing package gives, the answer is unknown (issue #1071): a proof cannot use it.
The answer is unknown too for a named type that the package does not know, as another package can have one that implements the interface (issue #1618).
So the value of an assertion to an interface of the package (`s, ok := x.(Shape)`) can be used only if `x` is a variable that the function declares (not a parameter) whose address is not taken and to which the function assigns only values of basic types and of types of this package, and no errors.
Else a use of the value is an error, because the sum type of the interface has no case for such a value: use a case for each struct type (`case Sq: return s.Area()`).
`_, ok := x.(Shape)` and a case that does not use its value are permitted.
(In v0.38 and earlier, a `case Shape` after a `case error` could use the value.)
The assertion is an error (`x.(interface{ Unwrap() error })`) if the interface has only methods from `Error`, `Unwrap`, `Is`, `As`, `Timeout` and `Temporary`, or if an error type of the program implements it.

An assertion to a type that `GoAny` has no form for (a pointer to a struct that is not an error, an array, a slice other than one of basic types or of `time.Duration`, a map, a function) is an error, and so is a value of such a type in an `any`.
A struct can have a slice, an array, a pointer or a float in a field.
A slice in an `any` is a second name for its memory, so a write through one of the two names is an error, as for a slice in a struct.
It has no form, with the reason in the error, if a field has a map, a function, a channel, a mutex, an error type of the program, a generic type, an interface other than `error`, or the struct itself.
An assertion to a type parameter, or to an interface with a type parameter in a method (`x.(interface{ Get() T })`), is an error, because the answer depends on the type argument.
An `any` can be a field of a struct, and a part of a named type (`type Vals []any`), a slice, a map value or a function type (issue #1618).
A field of type `any` has the form of the value that it holds, so a struct with one can be in an `any` too.
`==` between two `any` values is an error, and so is `==`, a `switch` or a map key with a type that has an `any` in it.
An `any` itself can be a map key: see "Maps".
An interface of the package, and a `sync.Map`, in a struct field or a named type is an error.
The panic message of a failed assertion is "interface conversion", not the text of Go.

**An error as an interface** ([#1630](https://github.com/kitproj/go2lean/issues/1630)).
`c, ok := err.(causer)` is supported if an error type of the package, `T` or `*T`, implements `causer`:

```go
type causer interface{ Cause() error }

if c, ok := err.(causer); ok {
	return c.Cause()
}
```

In the model `c` is the error itself, or nil if `ok` is false.
`c.Cause()` calls the method of the type of the error.
For an error of a type that go2lean does not know, such as one that an importing package gives, `ok` is unknown, and the model stops at `c.Cause()`, because that method can do anything.
No contract permits the stop, also not with `//lean:may_panic`.
So a function that gets the error from its caller needs a `//lean:requires` that excludes such an error, for example with a `//lean:def` function.
`Err.has` and `Err.assertIface` in `lean/Go2Lean/Errors.lean` are the definitions for the proof.

These are errors:

- another use of `c`: an argument, a result, a method value, a second assignment, or a use in a function literal, a `go` or a `defer` statement,
- `err.(causer)` with no `ok`, and a case `causer` of a type switch,
- an interface that is not declared in the package or the function, one that embeds another, and a local one that uses a local type,
- an interface that has only methods from `Error`, `Unwrap`, `Is`, `As`, `Timeout` and `Temporary` (but `interface{ Error() string }` is accepted: each error implements it),
- a call of a method that writes its receiver or a parameter, reads an input, uses the heap, or makes the same call again,
- a package that declares its own `error`, `bool`, `nil`, `true`, `false` or `panic`.

**Another package** ([#1618](https://github.com/kitproj/go2lean/issues/1618)).
An `any` can go to a function of another package and come from one, and it can hold a value of a type of another package.
In both packages it is the same `GoAny`, and the name of a type in it has the import path of the package of the type.
An assertion to an error type of another package (`x.(dep.CodeErr)`) is an error.
A model does not print an `any` with `fmt`.
A `//lean:trusted` function can, so a call that gives an `any` to another package is an error if a type of the program has a `String` or `Error` method with an effect (issue #667).
A type parameter of the other package can be an `any` of the caller (`gens.Id(x)`).

A `GoAny` can be a value that no Go value has, such as a `named` with too few fields.
A proof is for those too.
The contract of a `//lean:trusted` function is an axiom, so it cannot call a `//lean:def` that takes an `any`, or a value with an `any` in it: it could be true for each value of Go, and false for such a one.
The same holds for a call whose argument or receiver has a type parameter, because it can be an `any`.

**Proofs written for the `GoAny` of a package** (v0.38 and earlier).
`GoAny` had a case for each struct and named type of the package.
A proof that names such a case changes to the form of the type.
The cases of the basic types, `GoAny.nil`, `GoAny.err`, `GoAny.isNil`, `GoAny.ofError` and `GoAny.toError` are as before.

```lean
-- before
| h : x = GoAny.Point p => …
match x with | .Point p => some p | _ => none
-- after
| h : x = Point.anyForm.to p => …
Point.anyForm.of x
```

`simp` and `go_verify` know that `Point.anyForm.of (Point.anyForm.to p) = some p`.
A `cases x` has the new cases `named`, `list`, `ptr`, `float64` and `float32` in place of one for each type.

A contract can use `x == nil` and `x != nil` on an `any`.

## Maps

**A map with an `any` key** (`map[any]V`, issue #340) is an `AnyMap V` (`lean/Go2Lean/AnyMap.lean`).
Go compares the dynamic types and the values of two keys, and panics for a key that cannot be hashed.
The model knows the equality only of a *plain* key: nil, a bool, an integer, a string, or a value of a named type with only plain fields.
So `1`, `int64(1)` and `Kind(1)` are three keys.

An operation with another key (an error, a pointer, an array, a slice, a float) stops with `GoError.otherKey`.
So does each operation on a map that has such a key already, for example one that a caller gives: that map is `AnyMap.other`.
No contract permits this stop, also not one with `//lean:may_panic`, so a proof must show that each key is plain and that the map is not `other`.
`run-diff` says that the model does not know the result of such a call.

The model has a literal, `make`, `m[k]`, `v, ok := m[k]`, `m[k] = v`, `m[k]++`, `delete`, `len`, `m == nil` and `range`.
These are errors:

- `clear`, the functions of `maps`, `fmt` and `encoding/json` with such a map;
- a write in an entry (`m[k][i] = v`), a `delete` from such a map in an entry of another map, and a read with a value type whose zero value is not the Lean default, such as an array;
- an operation in an `init` function or in the first value of a package-level variable, itself or in a function that it calls: no proof covers it, and Go goes on where the model stops;
- an operation in a function literal or a goroutine of a function with `//lean:may_panic`, `//lean:on_panic` or a deferred `recover`, and such a function as a value there: the model could lose the stop;
- `any` as the type argument of a `comparable` type parameter;
- `len(m)`, `m[k]`, `has(m, k)` and `m == nil` in a contract. A function with `//lean:def` can say it in Lean:

```go
//lean:requires known(m, k)
//lean:ensures result == value(m, k)
func Get(m map[any]int, k any) int { return m[k] }

//lean:def m ≠ .other ∧ k.plain = true
func known(m map[any]int, k any) bool { return false }

//lean:def ((m.look k).getD default).toInt
func value(m map[any]int, k any) int { return 0 }
```

If `m ≠ .other`, `m.look k` is the value of a key or `none`, `m.size` the number of entries, and `m.live` is false for a nil map.
For `.other` no proof knows them.
See `examples/anykeys`: `go_verify` proves these contracts.
`run-diff` and `refute` cannot make a `map[any]V` as an argument, so they skip a function with one.

A map with another interface key (`map[error]V`, `map[I]V`), or with a key that is an array or a struct that holds an interface, is an error: the sum types of the interfaces have no decidable equality.

Map keys need Go equality. A pointer in the value model loses its address, so go2lean rejects keys that use such a pointer directly or inside a struct or array (#336). An address of a `//lean:heap` node keeps its identity. An unresolved `comparable` key may be a pointer and is rejected too.

A struct or an array with such a pointer is rejected in `==` and `!=` too (#452): the model would compare the pointed-to values, and Go compares the addresses.

**Types of size zero are not `//lean:heap` types (#450).**
Go may give two allocations of a zero-sized type (`struct{}`, a struct with only zero-sized fields, `[0]T`, and arrays and structs of these) the same address, so `&Z{} != &Z{}` can be false, and the Go spec leaves the comparison of such pointers unspecified.
The heap gives each node its own address, so a contract could prove a result that Go does not give. go2lean rejects `//lean:heap` on such a type, with the size computed through named types, fields and array lengths.
A type with one field that is not zero-sized (`struct{ N int; _ [0]int }`) is fine, and so is a value of a zero-sized type that has no address.
Comparing two pointers to a zero-sized type that is not on the heap is already rejected (no pointer identity in the value model).

The model of a map is a list of its entries, with no key two times (`lean/Go2Lean/Map.lean`). Contracts use `m[k]` (the value, or the zero value), `has(m, k)`, `len(m)` and `m != nil`.

`for k, v := range m` reads the entries in an order that the proofs do not know (`GoMap.orderAt`): its only property is that it is a permutation of the entries.
So a proof of a function with a `range` over a map holds for each order, as Go requires.
Each run of a loop has an order of its own, as in Go, also for two loops over one map or one loop that runs two times (issue #1578): `First(m) == First(m)`, for a function that gives the first key, has no proof.
So the order is an input, as the clock is: the function runs in `GoIO`, and so does each function that calls it.
The same holds for `slices.Collect`, `slices.SortedFunc` and `slices.SortedStableFunc` of `maps.Keys(m)` or `maps.Values(m)`, and for `maps.EqualFunc` and `maps.DeleteFunc`, which call their function in the order of the map.
`slices.Sorted` of the keys or the values gives the same for each order (`Std.mapsKeysSorted_order`), so it is no input.
A loop over a map is an error where the model cannot read an input: in a function literal, a function that calls itself, an `Error` method, and a function that is used as a value or called through an interface.
An `init` function can have one: it runs one time, and it reads this input and no other.
Go over the sorted keys there (`for _, k := range slices.Sorted(maps.Keys(m))`), or move the loop to a function of its own.
The loop must not change the map: no write or `delete` of an entry, also by a call that writes the map (see "Writes in a range loop" below).
The differential test runs the Lean model with the order of the entries, and Go with its random order, so a function whose result depends on the order shows as a difference.
A contract about which key comes first (`first == 1`) is not provable, because the model does not know the order, and `go2lean refute` says "Cannot decide: the model reaches GoMap.order" and not that the contract is false (a test in `cmd/go2lean/refute_test.go`).
The golean corpus program `maps/range-first-key` is of this kind:
Go admits each of three results, so the corpus runner classifies it `nondeterministic` and not `differ` (see CONTRIBUTING.md).
The range expression can be a variable, a call, or another expression, such as a field (`range e.Data`), an element (`range ms[i]`) or, for a string, a part (`range s[1:]`):
Go evaluates it one time, before the loop, and so does the model (issue #238).

A part of a slice (`for _, x := range s[1:]`) can be the range expression also in a function that writes a slice (#1566): `for _, x := range s[1:] { out = append(out, x) }`.
Go reads the elements from the memory of `s` at each pass, so a write of the elements of `s` in the body is an error (`s[i] = x`, `copy(s[2:], …)`, `set(s)`, or a write through another name of `s`).
`for i := range s[1:]` reads only the length, so its body can write them.
A part of an array (`range a[1:]`) and a part with a third bound (`range s[1:2:3]`) are errors in such a function.

## Strings

A string is a sequence of bytes that cannot change (`lean/Go2Lean/Str.lean`).
`len(s)` is the number of bytes, and `s[i]` is a byte (`uint8`).
A literal is its UTF-8 bytes. `for i, r := range s` decodes the UTF-8 runes as Go does: a byte that does not start a valid encoding gives U+FFFD.
`s[i:j]`, `string(p)` and `[]byte(s)` are supported (see the first table).
`[]rune(s)` gives the runes of `range s`; `string(runes)` and `string(r)` encode each rune in UTF-8, as Go does, with U+FFFD for a value that is not a valid rune.
`string(x)` for an `x` of at most 16 bits, such as a `byte`, is `string(rune(x))`.
For another integer that is not a rune it is rejected: write `string(rune(x))`.

`a + b` makes a new string; it panics if the length gets to 2^63, where Go runs out of memory. The functions of `strings` and `strconv` in the first table have Lean models (`lean/Go2Lean/Strings.lean` and `lean/Go2Lean/StringsMore.lean`), as `sort.Ints` has. Each model computes what Go computes, with these limits:

- `strconv.ParseUint` and `strconv.ParseInt` take each base. Base 0 reads a prefix (`0x`, `0o`, `0b`, or `0` for octal) and permits `_` between digits, as Go does; another base that is not from 2 to 36 gives an error. `strconv.FormatInt` and `strconv.FormatUint` panic for a base that is not from 2 to 36, as Go does.
- `strings.ToUpper`, `strings.ToLower` and `strings.EqualFold` and their `bytes` counterparts use the Unicode 17.0.0 tables from Go 1.27.4.
  Case conversion maps each decoded rune and encodes it again.
  Each invalid byte becomes U+FFFD. Simple folding compares the smallest rune in each orbit.
  Toolchains with a different Unicode version may disagree on newly assigned characters.
  The case conversion specs use `4 * len(s) + 4 < 2^63` to cover growth and output length.
  The models check the actual lengths on the non-ASCII path.
- `strconv.Quote` and the other quote functions are exact (`lean/Go2Lean/Quote.lean`). Which runes are printable comes from the model of `unicode.IsPrint`, of the Unicode version of `std/unicode`. The error messages of `strconv` and `net/url` use the same quoting as `strconv.Quote`.
- `strings.Replace` and `strings.ReplaceAll` panic when the length of the result gets to 2^63, where Go runs out of memory.
  The spec needs one of: `(len(s) + 1) * (len(new) + 1) < 2^63`; `len(s)` and `len(new)` less than 2^31; or a `new` that is not longer than a non-empty `old`.
  `strings.Repeat` panics for a negative count and when the length of the result is more than the largest `int`, as Go does; the spec needs `len(s) * count < 2^63`, or `len(s)` and `count` less than 2^31.
  `strings.SplitN` panics when it gets 2^63 parts, as `strings.Split` does.
  `string(runes)` panics when the length gets to 2^63.
- `strings.Fields` removes the white space runes of `unicode.IsSpace`, as `strings.TrimSpace` does. `strings.Trim`, `strings.TrimLeft` and `strings.TrimRight` read the cutset as runes, with U+FFFD for each byte that is not valid UTF-8, as Go does.
- `strconv.ParseInt` copies the code of Go, also for a bit size of 1: `strconv.ParseInt("-5", 10, 1)` gives -1 and a nil error in Go 1.27, and in the model. Its spec (`Strconv.parseIntWith_spec`) is for a bit size from 2 to 64, or 0.
- `strings.TrimSpace` removes the runes for which `unicode.IsSpace` is true: the six ASCII spaces, U+0085, U+00A0, U+1680, U+2000 to U+200A, U+2028, U+2029, U+202F, U+205F and U+3000.
- `strings.ToValidUTF8` and `bytes.ToValidUTF8` replace each run of invalid bytes once. Both check the output length. The initial capacity calculation adds the input and replacement lengths. The string version skips that calculation on valid input.
- `strings.NewReplacer(old1, new1, …)` gives a `*strings.Replacer`: the pairs, in the order of the arguments.
  It panics on an odd number of arguments, as Go does.
  `r.Replace(s)` reads `s` from the left; at each position it takes the first pair, in the order of the arguments, whose old string is there, writes its new string and goes on after the old string, so it does not read the new string again.
  An empty old string matches at each position and at the end; after it, Go looks again at the same position for a pair with an old string that is not empty.
  A `*strings.Replacer` can be a local, a parameter, the receiver of an inline call (`strings.NewReplacer("(", "").Replace(s)`), or a package-level variable whose value is `strings.NewReplacer` with an even number of arguments that have no call.
  `Replace` on a nil `*strings.Replacer` panics; on a `strings.Replacer` value it is an error, and `WriteString` has no model.
  The spec of `Replace` needs `(len(s) + 1) * (2 * m + 1) < 2^63`, or `len(s) < 2^40` and `m < 2^20`, where `m` is the length of the longest new string.
  The lemmas: no pairs gives `s` (`Strings.replacerText_nil`), no old string in `s` gives `s` (`Strings.replacerText_not_found`), and one pair with a non-empty old string is `strings.ReplaceAll` (`Strings.replacerText_single`).
  See `examples/replacer`.
- `strings.Split` panics when it gets 2^63 parts, as Go does, so a contract needs a limit on `len(s)`, such as `len(s) < 1000000000000`. `strings.Join` panics when the length of the result is more than the largest `int`, as Go does; its spec needs `(len(sep) + 1) * len(elems)` plus the lengths of the elements to be less than 2^63.

A contract can call the `bytes` functions of the first table other than `IndexByte`, `Join` and `Repeat`, with `[]byte` arguments.
A contract can call `strings.Split`, `strings.HasPrefix`, `strings.HasSuffix`, `strings.Index`, `strings.Contains`, `strings.TrimPrefix`, `strings.TrimSuffix`, `strings.TrimSpace`, `strings.ToLower`, `strings.ToUpper`, `strings.EqualFold`, `strings.Trim`, `strings.TrimLeft`, `strings.TrimRight`, `strings.Fields`, `strings.ReplaceAll`, `strings.LastIndex`, `strings.Count` and `strconv.Quote`, and use `decimal(s)` (see [contracts.md](contracts.md)).
See `examples/port`, `examples/probe` and `examples/httpget`, copies of code from Kit, and `examples/text`, `examples/textmore` and `examples/textbytes`.

## Errors

An `error` value is nil or a value that `errors.New`, `fmt.Errorf`, `errors.Join`, a `strconv` function or an error type of the package made (`Err` in `lean/Go2Lean/Str.lean`).
The model keeps the errors that each error wraps, and the identity of each sentinel.
The model computes `fmt.Errorf` messages for plain text, escaped percent signs, a single plain `%q` of a string or byte slice, and supported `%d`, `%s`, `%v` and `%t` arguments.
Other formats, including `%w`, give opaque text.
The model knows the text of `fmt.Sprintf` and `fmt.Sprint` in the common cases (issue #125).
See "The text of fmt.Sprintf" below. A `strconv` error has the text of Go, but the part from `strconv.Quote(s)` is not known.

- **Sentinels.** A package-level `var ErrX = errors.New("…")` that no function changes is a sentinel.
  So is a `var ErrX = fmt.Errorf("… %d …", MaxLen)` with a constant format and constant arguments, if its verbs are only plain `%d`, `%s`, `%v`, `%t` and `%%` and its arguments have basic integer, string or boolean types:
  Go makes it once, with a text that go2lean computes.
  A sentinel's identity is its Go import path and its name, such as `github.com/kitproj/go2lean/examples/errs.ErrNotFound` (issue #776), so no other error is equal to it.
  A variable whose value is another sentinel, of the package, of another package of the program or of the list below (`var ErrEOF = io.EOF`), is the same error, with the same identity (issue #784).
  These sentinels of the standard library have a model:
  `strconv.ErrSyntax` and `strconv.ErrRange` (a `strconv` error wraps one of them, as in Go), `io.EOF`, `io.ErrUnexpectedEOF`, `io.ErrShortWrite`, `io.ErrShortBuffer`, `io.ErrNoProgress` and `io.ErrClosedPipe`, and `fs.ErrInvalid`, `fs.ErrPermission`, `fs.ErrExist`, `fs.ErrNotExist` and `fs.ErrClosed`, with the same variables of `os` (`os.ErrNotExist` is `fs.ErrNotExist`, so they have one identity), `context.Canceled`, `context.DeadlineExceeded` and `http.ErrServerClosed`.
  The model takes them as fixed errors, so in a program that writes one of them (`io.EOF = nil`) or takes its address, a use of one, and a use of a function of the standard library that can read one (it gives an error, or it is of a package such as `os`, `io` or `bufio`: `os.IsNotExist`, `sc.Scan()`), is an error of go2lean (issue #1184).
  Each other call of `errors.New` makes a new error, which is equal to no other error.
- **Comparisons.** `err == nil`, `err != nil`, and `err == ErrX` or `err != ErrX` for a sentinel `ErrX` (`Err.isSentinel`: `err` is the sentinel, not an error that wraps it).
  `err == x` and `err != x` for a value `x` of a string error type (`type Error string`), such as a constant `const ErrShort Error = "…"`, compare the type and the text, as Go does (`Err.isStr`).
  Go compares other errors by pointer, which the model does not have, so the translator rejects them, and `==` on structs with an `error` field.
- **`fmt.Errorf` with `%w`.** With one `%w`, the error wraps the argument (`errorfW`), and `errors.Unwrap` gives it.
  With two or more, it wraps the arguments that are not nil (`errorfWs`), and `errors.Unwrap` gives nil, as in Go.
  The argument of a `%w` must be an error, and the verb must be a well-formed `%w`, as Go reads it: flags, a width and one precision (`%5w`, `%-w`, `%.2w`) change the text, not the wrapping, and Go wraps.
  A call that the model cannot read as Go does is rejected, not translated with a wrap: a `%w` with no operand (Go prints `%!w(MISSING)`), an extra operand, `%#w`, an argument index (`%[1]w`), a `*` width, a verb that Go reads as another one (`%..w` is the verb `.` and then the text `w`; `%%w` is a `%` and the text `w`; `%!w`), a format that ends in a verb, and a non-constant format.
  The operand of a `%w` is evaluated once, in order with the other operands.
- **`errors.Is(err, target)`.** The target must be nil, a sentinel of the package, a sentinel of the standard library in the list above, or a value of a string error type of the program (`Err.hasStr`: a value of the same type with the same text).
  The model looks for the sentinel in `err` and in the errors that it wraps, depth first, as Go does (`Err.hasId`).
  With these targets the model is exact. In Lean, `Err.hasId_of_sentinel_eq` uses direct equality to determine which sentinel matches.
  An `errors.Is` match alone leaves other matches possible through `errors.Join`.
- **`errors.As(err, &v)`.** `v` must be a local variable of an error type of the package (`var ke KeyError`), a pointer to one (`var pe *PtrError`), `*strconv.NumError` or `*exec.ExitError`.
  The model finds the first value of that type in `err` and the errors that it wraps, and writes it to `v`.
  A `T` target finds a `T`, and a `*T` target finds a `*T`, not the other: they are two types in Go.
  For a pointer target, see "Pointers as errors" below.
  The call must be the condition of an `if` (or `!` of it), the only expression of a `case` of a `switch` with no tag (or `!` of it: Go then makes the call only if no earlier case matches), the value of an assignment, a statement, or the value of a `return`, because it writes `v`.
- **`errors.Unwrap(err)`** and **`errors.Join(errs...)`**. `errors.Join` gives nil if each error is nil.
- **Error types of the package.** The type must be a local struct with an `Error() string` method on either receiver form, or a local named string with that method on a value receiver.
  A package-level variable can have a value of such a type (`var ErrV error = VE{1}`), if the `Error` and `Unwrap` methods, with the functions that they call, do not use it, and if no function changes the variable (issue #1767).
  An `init` function cannot make such an error.
  Struct fields must be integers, `bool`, `string`, `error`, or a pointer to an unexported slice type of `uintptr`, `uint` or `uint64` (`type stack []uintptr` and a field `*stack`, issue #1630).
  The model has the slice behind such a pointer as a value, so nothing may write it. go2lean checks that in the whole package, also in code with no proof:
  - the field is not exported, and `stack` is only used in `*stack` (a field, a receiver, a result of an unexported function) and for a local variable of a function that go2lean proves;
  - that variable starts with `make`, a literal or a part of a local array, and the function returns its address, with `return &st`;
  - code with a `*stack` reads an element or the length, ranges over it, calls a method of it, compares it with `nil`, or gives it on as a `*stack`. It does not write it, and does not give it to a call, an interface or a type parameter;
  - no package that can be in one program with this one imports `unsafe`, `reflect` or `C`, or has assembly: such code can write the slice through the error itself (`reflect.Value.Clear` does, for a field that is not exported). go2lean looks at the packages that import this one, directly or not, and at all that they import, also in other modules. A test file does not count. The package itself also has no value of a type of `reflect` that the library gave it (`json.UnsupportedValueError` has one).

  Named string errors keep the original string and the Go type identity, so a type assertion or `errors.As` distinguishes two named strings with the same contents.
  An `Unwrap` method with a pointer receiver is visible only through a boxed pointer (issue #686).
  An `Unwrap() error` method is permitted (on a value receiver or on a pointer receiver); `Is`, `As` and `Unwrap() []error` methods are not.
  The `Error` and `Unwrap` methods, with the functions that they call, must not make or assert an error of the type itself (`func (e E) Unwrap() error { return e }`, `w, ok := e.err.(E)`), also not through another type whose methods make one (issue #1679).
  The `Error` and `Unwrap` methods must not have `//lean:may_panic` and must not write their receiver: the model reads them as values, so their proofs that they do not panic are necessary (with a pointer receiver, the contract needs `//lean:requires e != nil`).
  The two methods also must not use a `//lean:heap` node or a package-level variable that a function changes (issue #827), if the program makes an `error` of the type. A type whose `Error` the program only calls itself can.
  Another `//lean:requires` is a condition on the values that can be an `error`, such as `w.cause != nil` for a type that wraps an error (issue #1630).
  The proof of each function that makes an `error` of a value of the type must show it there. Go does not panic at that place, so go2lean asks for more than Go does. `//lean:may_panic` and `recover` do not change that.
  go2lean must see each place where a value becomes an `error`, so a type with a condition has these limits:
  - it is an unexported struct with no exported field (`json.Unmarshal(b, err)` could write one), and no variable, no other type and no exported function has it in its type;
  - code that go2lean does not prove (a function that is left out, a `//lean:trusted` function, a function literal, a `go` or a `defer` statement) only reads its fields and calls its methods;
  - a function that can make such an `error`, and that has a `//lean:requires` or a parameter that is not a plain value (a pointer, a slice, a map, a function, an interface other than `error`), is only called directly, by code that go2lean proves. Other code could break the line, or give one pointer two times. So it is also not a function value, and not an exported method, because a function such as `json.Marshal` can call that. The receiver of a method can also be a pointer to a plain value that the method does not write;
  - each of its methods with a pointer receiver only reads a field of the receiver, calls a method of it or compares it with `nil`, also where go2lean proves the method: any code can call a method, and a write would come after the check;
  - the condition uses only the fields of the value, constants and builtins, and not a variable or a function;
  - no package-level variable gets a value from code that can make such an `error`, and no `init` function runs such code;
  - a value of it does not go to a function of another package (such as `fmt.Sprint(w)`; its text `w.Error()` can), to another interface than `error`, or to a type parameter.
  - another package that calls a function that can make such an `error` does not translate yet.
  A value of the type can be an `error` (a return, an assignment, an argument), and `fmt` prints the text of its `Error` method.
- **Error types of other packages.** A named string type of another package of the program, such as `lz4errors.Error`, is an error type here if the model of that package has it as one.
  Its values can be an `error`, a target of `errors.Is`, an operand of `==`, and the type can be the target of `errors.As`.
  A struct type of another package cannot be made an `error` outside that package.
  A proof that needs the text of `err.Error()` must unfold the `Error` method of the other package.
  The contract `err == x` does not give the text.
- **Pointers as errors.** The usual form in Go is a pointer receiver, and `return &MyErr{…}`.
  A pointer is a value with one owner in the model (see "Pointers"), so the translator permits a `*T` as an `error` only as `&T{…}`: a variable could be a second name for the value, and a nil `*T` in an `error` is not a nil `error`.
  The target of `errors.As` is `var pe *T` and `&pe`.
  In Go, `pe` then points to the value that the error holds, and in the model it is a copy; so the translator permits only the uses of `pe` that cannot tell the difference:
  `pe == nil`, `pe != nil`, a read of a field, a call of a method that does not write its receiver, and an assignment to `pe`.
  A write through `pe` (`pe.Code = 1`, `pe.Code++`), `&pe.Code` and a copy of `pe` are rejected.
- **`*exec.ExitError`.** `errors.As(err, &e)` with `var e *exec.ExitError` finds it, and `e.ExitCode()` gives its exit code (`-1` if a signal ended the process; a panic if `e` is nil).
  The model knows no more of a command that failed: a proof cannot say which code it is.
  The other methods and the fields of `e` (`Stderr`, `ProcessState`, `Pid`) are not modelled, and neither is another `*os.ProcessState`.
- **`*strconv.NumError`.** A `strconv` function that parses gives a `*strconv.NumError` with `Func` (such as "Atoi"), `Num` (the input) and `Err` (`strconv.ErrSyntax`, `strconv.ErrRange`, or another error), as Go does.
  `errors.As(err, &ne)` with `var ne *strconv.NumError` finds it, also in an error that wraps it.
  The code can read `ne.Func`, `ne.Num` and `ne.Err`.
  The methods of `ne` (`ne.Error()`, `ne.Unwrap()`) are not modelled: use `err.Error()` and `ne.Err`.
  For proofs, `go_norm` evaluates `Atoi`, `ParseInt` and `ParseUint` on byte literals up to 128 bytes with literal base and bit size where applicable.
  The limit bounds the work of simplification.
  It does not restrict the parser.

A contract can use `err == nil`, `err != nil`, `err == ErrX`, and `errors.Is(err, ErrX)` (see [contracts.md](contracts.md)). See `examples/errs`.

**The text of fmt.Sprintf** (issue #125).
The model knows the text of `fmt.Sprintf` when the format is a constant and each verb is `%v`, `%d` (an integer), `%s` (a string), `%t` (a bool) or `%%`, with one argument for each verb.
The text of an integer is the text of `strconv.Itoa` (`Strconv.itoa`), a string is its bytes, and a bool is `true` or `false`.
`fmt.Sprint` with integer, `string` and `bool` arguments is known too:
Go puts a space between two arguments when neither is a string.
`fmt.Fprintln` to a buffer puts a space between each two and a newline at the end.
In each other case (another verb, a flag, a width, a float or an `error` argument, too few or too many arguments) the text is an unknown function of the format and the arguments, as before.
So `fmt.Sprintf("%v/%v", n, m)` is `strconv.Itoa(n) + "/" + strconv.Itoa(m)` (see `NewProgress.text` in `examples/progress`).

`fmt.Sprintf` panics in the model when a text that it knows gets to 2^63 bytes; no machine has the memory for it, and Go runs out of memory first.
So the spec of `fmt.Sprintf` needs `Fmt.fits format args`: the length of the format and the most bytes of each argument (21 for an integer, 5 for a bool, the length of a string) are less than 2^63.
With a constant format, `go_verify` reads the verbs and gives that sum; a contract with a string argument needs a limit on its length, such as `len(s) < 1000000000000`.
The result has at most that many bytes (`Fmt.bound`), so a contract can bound the length of the text.
`fmt.Sprint` is the same (`Fmt.sprintBound`: one more byte for each argument).
See `examples/text` (`Sprintf`, `Sprint`, `Format`, `SprintAll`) and `examples/httpget`.

The arguments of `fmt.Errorf`, `fmt.Sprintf` and `fmt.Sprint` must have a basic type (an integer type, `string` or `bool`, not a named type, but for the forms below) or be an `error` (or a value of an error type of the package).
The model gives each argument as its Go type and its value, so the same arguments give the same text, as in Go.
A named integer with a translated type can also be formatted with `fmt.Sprintf` and a constant format containing one plain `%d` and literal text, including `%%`.
The call uses the underlying integer and requires that its method set have no `Format` method.
In `fmt.Errorf` and `fmt.Sprintf` with a constant format, an argument for a plain `%s`, `%v` or `%q`, also with a width or a flag other than `#`, can have a named type of the package with a `String` method: the model calls the method, as fmt does, and gives fmt the string.
The method needs a value receiver, and the type no `Error`, `Format` or `GoString` method and no slice, map or pointer.
It must be pure (see below), and it must not panic, as fmt recovers a panic of `String` and prints it: its contract has no `//lean:may_panic` and no `//lean:requires`, or nothing in its body can panic.
Another package that calls the function does not see the proofs of this one, so there nothing in the body of `String` may be able to panic.
An `error` argument of `fmt.Errorf` or `fmt.Sprintf` needs a constant format with one verb for each argument, and the verb of the error must be `%v`, `%s` or `%q` (or `%w` in `fmt.Errorf`), with no `#` flag.
Other verbs (`%T`, `%d`, `%#v`) and an extra argument print the dynamic type of the error, which the model does not have.
`fmt.Sprintf(format, args...)` has an unknown text, which is an input (`GoIO`, `Std.fmtSprintfArgs`): an element can hold a pointer, and the program can write that memory between two calls, so a proof cannot say that two calls give the same text (issue #1630). A proof can use that the text has at most 2^61 bytes, such as for `prefix + fmt.Sprintf(format, args...)`.
`fmt.Sprintln(args...)` also reads a fresh input, with the same bound on the result including its final newline.
Use the call as a value with a typed slice.
A standalone call statement and separate arguments are unsupported.
Both slice forms allow checked `Format` methods of the package (see "Format and GoString methods" below).
`fmt.Sprint` and `fmt.Errorf` with `args...` are errors.

**Exact text of an error in `fmt.Sprintf`** (issue #640).
Two forms of `fmt.Sprintf` have the exact text of an ordinary error, not an unknown one:
`fmt.Sprintf("%v", err)` (`Std.fmtSprintfError`; a nil error is `<nil>`), and a constant format of literal text around `%q` of a `string` and `%v` of an error, such as `"key %q: %v"` (`Std.fmtSprintfQuotedError`; the literal text has no other `%`, and the key is quoted as `strconv.Quote` does, also for invalid UTF-8).
`err` is an `error` or a value of an error type of the package (a pointer only as `&T{…}`: a nil `*T` in an error is not a nil error).
The checks of the Format, GoString, String and Error methods above run first, so an error whose `Error` is not pure is still rejected.
Every other format (`%s`, `%+v`, `%10v`, text around a single `%v`, the verbs in another order) keeps the unknown text of the paragraph above, as before.
The quoted form reads the Unicode tables (`IsPrint`) and requires its output to fit in a Go string.
Inside an `Error` method used by the error model, it uses the opaque formatter so that the method can be proved to return for every receiver.

**A call of `Error()` of an `error`** (issue #859).
`err.Error()` reads the text of the error in the model.
The model does not have each error type of the program: not a generic type, a type that is local to a function, a struct with no name, an unexported type that a package leaves out, or a type of a package that does not translate.
A `//lean:trusted` function can give a value of such a type.
So a call `err.Error()` is rejected if the package, or a package that it imports, directly or not, has such an error type whose `Error` is not pure (the rule below), or an error type of an imported package that can hold, in any field, a value of a type of the program with a `Format`, a `GoString`, or a `String` or `Error` that is not pure (issue #870).
It is also rejected if the `Error` of such a type has something in its body that can panic, since a panic there ends the function (issue #930): an index, a slice expression, a read through a pointer other than the receiver (or the receiver too, if the body assigns it), a division by a variable, a type assertion, a comparison of interface values, or a call of code that go2lean does not know to be free of these.
So is a call if the method comes from an embedded pointer or interface, which can be nil.
The contract of a method shows that it cannot panic only in its own package: for a method of another package the body decides, since nothing says that its proofs are checked.
So the `Error` of an imported package that calls `Error()` of an error that it wraps, or reads `names[k]`, makes `err.Error()` of an unknown `err` an error here, also if that package proves it.
If go2lean knows where `err` comes from (below), only the types that it can have count.

This rejects more than it has to: the types of the program decide, not the value of `err`, and "not pure" is not "has an effect".
An `Error` that reads a package variable, prints a field of type `any`, or uses `append` is not pure, so one such type in a package that you import makes each `err.Error()` of your package an error.
To fix it, make that `Error` method pure, or give the text with a method of another name.

**`errors.Is`, `errors.As` and `errors.Unwrap`** (issue #872) call the `Is`, `As` and `Unwrap` methods of the error, and the model does not run those of a type that it does not have.
So a call is rejected if the program has an error type with such a method (`Is` or `Unwrap` for `errors.Is`, `As` or `Unwrap` for `errors.As`) that can do more than give an answer. go2lean accepts a method with `return`, `if`, `switch`, assignments to its local variables and a `range` over a slice of its receiver, that reads its receiver, its argument, and variables that never change:
`return e.err`, `return t == ErrX`, `o, ok := t.(*T); return ok && o.code == e.code` (a read through `o` only where `ok` is true), `return errors.Is(e.err, t)`.
Any other statement, a call of a function or a method of yours, an index, a division, `==` of two interface values other than the argument of `Is`, and a method of an embedded pointer or interface make the call an error.
`errors.Is(err, nil)` calls no method, and is always accepted.
An `Unwrap` must also give back `nil`, a field of its receiver or a part of one, a sentinel, or an error with no `Unwrap` (issue #1531):
`return e` and `return &E{…}` can make a chain with no end, and Go never returns from `errors.Is`.

**A constant argument of Fprint** (#698).
For a local named string constant passed as the only data argument to `fmt.Fprint` on a `bytes.Buffer` or `strings.Builder`, the translator can compute the text of a value method.
It uses `Error` before `String`. The method must have a single return made of string constants, a conversion of its receiver to string, or concatenations of those expressions.
The checks for formatting hooks still apply.
Other named types are an error (see "Output to a buffer").

**Format and GoString methods** (issue #642). fmt calls the `Format(fmt.State, rune)` method of an argument (`fmt.Formatter`), for every verb, and `GoString() string` for `%#v`.
The model does not run them, so a call of `fmt.Errorf`, `Sprintf`, `Sprint`, `Sprintln`, `Printf`, `Print`, `Println`, `Fprint*`, `Append*` or of the `log` print functions is rejected if an argument can be printed by such a method of a type of the package or of a package that is not the standard library: a type whose method set has it (a value or a pointer receiver, as Go sees it, also a promoted one), an exported field, element, key or target of a struct, slice, array, map or pointer argument, also an exported field of a struct that is embedded with an unexported name (issue #816), and, for an interface (`error`, `any`, a named interface), any type that implements it, of the package or of a package that it imports, directly or not: a named type, exported or not, a type that is local to a function, and a struct with no name that gets its methods from an embedded field (issues #819, #843, #844).
A package counts also if only the bodies of an imported package use it (issue #845).
If go2lean cannot read or type-check a package that the program imports, it does not know these types, and rejects the argument.
For a call with several results as the arguments (`fmt.Println(f())`), each result that fmt prints is checked as an argument (issue #808). `Print`, `Println`, `Fatal`, `Fatalln`, `Panic` and `Panicln` of `fmt` and `log` are the only functions that can take several results in this way: `f(g())` is an error for every other function if `g` has more than one result.
A program with no such method is not affected.
The standard library types that have a `Format` method (`*big.Int`) are not user code and are not rejected.

Both `fmt.Sprintf(format, args...)` and `fmt.Sprintln(args...)` accept a `Format` method of the package because the model leaves the formatted bytes unknown (issue #1630, `internal/translate/fmtfree.go`).
The method must end, and must change nothing but the text, by the rule for a pure `String` or `Error` method below, with these changes:
  - it can call `Flag`, `Width`, `Precision` and `Write` of its `fmt.State`, write to it with `io.WriteString` and `fmt.Fprint*`, and give it to a function or method of the package for a parameter of the type `fmt.State`. Any other use of the state is an error: an assignment, a conversion, a type assertion, a function literal, `go` and `defer`;
  - a switch on the verb counts for each verb by itself, so a method can call itself with another verb (`f.Format(s, 's')` in the case of `'v'`), but not with the same one, directly or not;
  - it can print an `error` field of its receiver, or the result of a method that only returns that field (`w.Cause()`), as an `Error` method can;
  - it can also call `path.Base`, `filepath.Base` and `runtime.FuncForPC`, and `Name`, `FileLine` and `Entry` of a function that `runtime.FuncForPC` gave.
A `GoString` method, a `Format` method of another package, and a `Format` method in any other print are still errors, also if they are pure.
A value given to code of another package of the program (an argument for an interface, a type parameter or a function, a receiver) is checked at the call, and a type argument, and a pointer to it, where the code writes it, also in a signature or a type declaration (issue #876; so `dep.Box[A]` in the signature of a `//lean:trusted` function is rejected if fmt can reach such a method from `A`, also if `dep` never prints it), because that code does not see each type of its callers: it is rejected if fmt can reach such a method from a type that the other package does not see, also through a field of it (issues #667, #822).
A call is accepted if the function can neither print the value nor keep it.
It, and each function that it calls, must not call a method of an interface, give an interface to the library (so it uses no `fmt`), call a function value, use a package-level variable, or start a goroutine.
Such a function only moves the value (`dep.Mk(x)`, `l.Add(x)`), so the check is at the call that gets it next: a print, or a call such as `dep.Mk(x).Show()`.
A `String` or `Error` of such a type counts with any type of the program inside the values that its receiver holds (issue #882).
That is what the receiver holds, not what the body prints: if the package that is called, or another one that yours imports, has a type with a `String` or `Error` that is not pure, an error that wraps an error, or that has an `any` field, can hold it, so the argument is rejected also if the error never holds such a value, or never prints it.
A generic function can make a `*T` with `new(T)` or `&x`, so a type argument `A` with such a method on `*A` only is rejected too, also if the function prints only the value (issue #869).
An interface with a method that has a type parameter (`interface{ Get() T }`) counts as implemented by each type with methods of those names (issue #871).
A value of the standard library can print a value of the program too (issue #826). The `Error` of a `*net.OpError` calls the `String` of a `net.Addr`, so a print of an `error`, and a call of `err.Error()`, is rejected if the program has a type with the methods of `net.Addr` whose `String` is not pure.
Not checked: a `*quick.CheckError` and a `*quick.CheckEqualError` of `testing/quick`, whose `Error` prints values of the program with `%#v`.
Inside the `String` and `Error` methods of the program, a `reflect.Value`, a context, an `expvar.Map`, a `sql.Null`, a `slog.Attr`, and an interface that can hold one of them, count as a value of any type of the program (issue #961).
The same rule covers the `String` and `Error` methods (issue #643), which fmt also calls and the model drops: an argument that can be printed by a user-defined `String` or `Error` method that is not pure is rejected.
A method is pure (`internal/translate/fmtpure.go`) if it reads its receiver, its fields and its arguments, constants and locals, assigns only locals, ends (issue #769), and calls only:
  - pure functions and methods of the package, with no recursion;
  - the functions of the standard library in the list `pureStdFuncs`, by name: the functions of `strings`, `strconv`, `unicode`, `unicode/utf8` and `math` that take only strings, numbers, bools and runes, and `strings.Join`, `errors.New`, `errors.Join` and the `[]byte` functions of `unicode/utf8` that only read their argument.
    Not pure: a function that writes a slice (`utf8.EncodeRune`, `utf8.AppendRune`, `strconv.Append*`), that calls a function (`strings.Map`, `FieldsFunc`, `IndexFunc`, `TrimFunc`, ...) or a method of an error (`errors.Is`, `errors.As`, `errors.Unwrap`; `As` also writes its target), and any other function of the standard library;
  - the methods of a local `strings.Builder`, and `fmt.Sprint`, `Sprintf`, `Sprintln`, `Errorf` and `Fprint*` to a local `strings.Builder` (`fmt.Fprintf(&sb, …)`: `&sb` is pure only as that first argument, since anywhere else it could be stored in an `io.Writer`, a slice or an `any` and written through that), if fmt prints each argument with no user-defined `Format`, `GoString`, or `String` or `Error` that is not pure, by the same rule as any print call;
  - `Error()` of an interface, if each implementation is pure: each type of the package and of the packages that it imports, directly or not, also an unexported or a generic one (issue #856), and with any type of the program inside an interface that it holds in any field, also in a map or a slice, or inside a value that it holds (issues #870, #877, #878), also a type of another package in a field or an element of that value (issue #887).
    This rejects two programs in which Go has no effect: a pointer there counts too (a type of your package with a field `*dep.A`, though fmt prints only its address), and so does a method that is pure, if the type of the other package holds it from a third one (your type has a field `dep3.S`, and `S` has a field `dep.Q` with a pure `String`: package `dep3` does not know the body of that `String`; a field `dep.Q` in your type is accepted).
    Any other interface method is not pure (issue #787): a value of the standard library can implement it (a `*sync.Mutex` for `Lock()`, an `http.HandlerFunc` for `ServeHTTP`, an `*exec.Cmd` for `Run()`), and the rule cannot see its body.

A `//lean:trusted` function of another package can call other methods of the value through the library, such as `MarshalJSON` through `json.Marshal`, or through an interface (issue #1667).
A call that gives it a value that can hold a type of the program with such a method is an error if the method uses a variable that changes or the heap, reads an input, or can write its receiver.
A `//lean:trusted` function of this package can make the call: go2lean sees there that the state can change.

A pure method may not make a value of a type of the standard library that has methods, nor of an array, slice, map, pointer, channel or struct type that holds one (a composite literal, `new`, a conversion such as `http.HandlerFunc(f)` or `time.Duration(n)`, or `var x T`); the one exception is a `strings.Builder` variable, which must be declared as `var sb strings.Builder` (`sb := strings.Builder{}` is a literal, and is rejected).
The check is of those four forms: `make([]time.Time, 1)` and a literal of a struct type of the program with a `time.Duration` field are accepted.
Such a value is a zero value or a copy, and a pure method still cannot call its methods (a method of the standard library other than those of a local `strings.Builder` is not pure, an interface method other than `Error` is not pure, and `&` is not pure except as the writer of `fmt.Fprint*`).
It may not use a function as a value (only call it): a function value can become a method of such a type (`expvar.Func`, whose `String` fmt calls).
So the interface values in a pure method hold only types of the program, which the rule checks, or the errors that the functions of `pureStdFuncs` give, whose `Error` methods only read the error.
Each function of `pureStdFuncs` gives only basic types, slices of them, and `error`; `TestPureStdFuncs` checks this, and a new entry must keep it.

A pure method can read a variable of its package, such as a table of names, if nothing in the program can change it (issues #915, #930).
The variable has only basic types, and arrays, slices, maps and structs of them, or it is an `error` from `errors.New`.
The value of a slice or a map is a literal.
Each use of the variable reads an element, a field or the length, or ranges over it: a use that writes it, takes its address, or gives the slice or the map itself to other code makes the methods that read it not pure.
An exported variable of another module is never one of these.

**Where a value comes from** (issue #930).
For an argument of type `error` or of another interface type, go2lean looks for the values that it can have.
If it knows them all, only their types count, and not each type of the program.
It knows nil, a value of a concrete type, a local variable by the last assignment before the print or, if go2lean does not know which one that is, by all the assignments to it (issue #1046), the result of a function or method of the program by its `return` statements, `errors.New`, `errors.Join`, `fmt.Errorf`, the errors of the standard library functions in the list `cleanStd` (`os.Stat`, `os.Open`, `strconv.Atoi`, `url.Parse`, `time.Parse`, ...), `filepath.Walk` and `filepath.WalkDir` of a function literal by its `return` statements, and `io.EOF` and the like.
It knows a value from a local channel (`x := <-events`) by all the sends to it, if the variable only has channels of `make` and the code uses it only to send, to receive, in `close`, `len` and `cap`, in a comparison, and as an argument for a parameter of type `<-chan T` or for a function of the package that uses it in the same way (issue #1047).
It does not know a parameter, a field, an element, a value from another channel or from a `range` over a channel, a `range` or a type assertion, a variable whose address is taken, or the result of a call of an interface method, of a function value or of any other function of the standard library: for these, each type of the program that implements the interface counts, as above.
The error names the expression whose values go2lean does not know, and its place, if it is not the argument itself (issue #1048).
If the package, or one that it imports, writes an error into one of the standard library (`pathErr.Err = x`) or writes a variable of the standard library that can hold such a value (`io.EOF = x`, a `range` into it, its address), go2lean does not know the errors of `cleanStd`, `io.EOF` and `errors.Join`.
A use that can make such a write counts as one, also in a library that you import: a call of a method `Unwrap` of an interface that does not give one `error` (`Unwrap() []error` gives the slice that a joined error has), a use of package `reflect` that is not in the list `reflectReads` of harmless ones (so `Set`, `Convert`, `Method`, `Call`, `Addr`, ...), also through an interface, a conversion of an `unsafe.Pointer` to any pointer, and `unsafe.Slice`.
Large libraries have such uses. A new error of `cleanStd` is known also in such a program if no other code can have it:
`_, err := os.Stat(p)`, and then only comparisons, `errors.Is(err, target)`, `err.Error()`, prints and `return` before the print of `err` (issue #1046).
The code between them does not give `err` to another function, copy it to another variable, or use it in a function literal, and `err` is not itself a copy (`err := e`).
The print is not in a `defer` or `go` statement, which runs after, or together with, the code that follows.
An error that other code can have, `io.EOF` and `errors.Join` are often not known in such a program.

The methods of a package of another module count by their source, with the rule for a package that yours imports, and one more: the text must be the same at each call, since code that go2lean does not translate can change it between two prints (issue #930).
So such a method is accepted only for a value with no pointer, slice, map, channel or interface in it, and if its body does not range over a map, print an address, compare pointers or read a capacity.
An error that is a pointer (`&NotFoundError{...}`), or that wraps another one, is rejected.
So `fmt.Errorf("...: %w", err)` with an `err` of unknown origin is still rejected in a program that imports a large library, if any `Error` in it is not pure.
An `Error` that prints an `any` field, or that calls the `Error` of an error that it wraps, is not pure in a package that others import.

A call of a function value does not give its arguments to other code if each value of the variable is a function literal, or a function of the package: a local variable, a variable of the package that is not exported, or a parameter of an unexported function that the package only calls.
A generic function of another package that only moves the values of its type parameters (`func First[T any](s []T) T`) does not print them, so its arguments are not checked.

A loop must end: a `range` over a slice, an array, a string, a map or an integer, or `for i := a; i < b; i++` (or `i > b; i--`) where `b` does not read `i` and reads only variables of plain value types (basic types, and arrays, slices, maps and structs of them: not an interface, a pointer, a channel, a function or a `strings.Builder`, which another name or a method could change; so `i < len(p.Items)` of a pointer receiver is rejected, use a `range`), and the body changes neither `i` nor a variable that `b` reads (an assignment, `++`, `--`, a range with `=`, a method call on such a variable or `&` of it counts as a change: `sb.WriteString` or `fmt.Fprintf(&sb, …)` in a loop bounded by `sb.Len()`); any other `for`, a `goto`, and a `range` over a function or a channel are not pure.
A recursion is not pure: a method that calls itself, directly, through another function or through an interface method, or through fmt (a `String` that prints its receiver, `fmt.Sprintf("%v", c)` in `c.String()`, or a field, an element or a wrapped value of its own type, which can be a cycle).
In Go such a recursion that does not end is a fatal stack overflow, which fmt does not recover, and the model of the print call returns.
The one recursion that is pure: an `Error` method that does not assign its receiver and that prints, or calls `Error` of, an `error` field of it (`fmt.Sprintf("key %q: %v", e.Key, e.Err)`, `e.Err.Error()`), through `Error` methods alone.
For a print, the format is a constant with one verb for each argument, and the verb of the error is `%v`, `%s`, `%q` (or `%w` in `fmt.Errorf`) with no `#`: with `%d` or `%#v`, fmt prints the fields of the error, and calls a `Format` or a `GoString` in them (issue #1836).
Each such call goes to an error inside the one before, and the errors of the model are finite trees: a pointer as an error is only `&T{…}`, so code in the subset cannot make an error that wraps itself.
(Code outside the subset can, and an error that wraps itself is not a value of the model.)
A finite tree can still be deep: an error wrapped a few million times (or nested `errors.Join`) overflows the stack when it is printed, in Go, and that fatal error is not detected; see below.
The usual idiom for a number, `fmt.Sprintf("%d", int64(c))`, has no recursion, and neither has a plain `%d` of a named integer, which fmt prints without its `String` method.
A variable of the package, a write of a field, an element or memory behind a pointer, an `append`, a closure, `panic`, a channel, an `unsafe.Pointer` and a call of a function or method of another package that is not the standard library are not pure.
A `String` or `Error` method of another package of the module, which fmt can call here, is decided in the translation of its own package (issue #731), by the same rule with two changes, because that package does not see the types of its importers: any call of an interface method, `Error()` too, is not pure, and neither is a print (`fmt.Sprintf` and the like) of a value whose type can hold an interface, a type parameter or a function (so an `Error` that prints a wrapped `error` field is pure only in its own package).
Such a method is not pure either if the model of its package leaves it out or if its package does not translate.
A method of a package of another module is not pure.
A read of memory behind a pointer is pure through the receiver (`p.X` of a `*T` receiver, and the receiver of each method of the program that it calls, such as `t.P.Get()`) and through an index of a pointer to an array (`t.P[0]` of a `*[2]int` field); `*p` and a field through any other pointer are not pure.
Such a read has no effect; a nil pointer panics there, which fmt recovers.
The rule rejects some methods that are pure (issue #769): a `%5d`, or two `%d`, of a named integer with a `String` method (only a single plain `%d` is exempt, so the receiver itself cannot be printed that way), a `%v` of a field of a type parameter (`Box[T].String` printing `b.V`, which can be any type of the program), a function value as an argument of the standard library (`strings.TrimFunc(s, unicode.IsSpace)`), a conversion to a type of the standard library with methods (`time.Duration(n)`, though fmt would only call its pure `String`), a variable or a literal of such a type (`time.Time`), and an interface method other than `Error` (`s.Sizer.Len()`, `x.String()` of a type parameter); #783 lists the first ones.
A panic of a method that fmt recovers (a nil dereference, an index out of range) is not detected: fmt prints a text for it, which the model does not know either.
A fatal error of the run time that fmt does not recover is not detected when it comes from the size of the data, as anywhere in the model: running out of memory in a large `make` or `strings.Repeat`, and a stack overflow when an `Error` method prints a very deep error (the recursion above ends, but its depth is that of the error).
The rule only excludes a recursion or a loop that does not end.

## Switch

The cases of a `switch` run from the top, and the first case that matches stops the switch, as in Go.
A case can call functions (issue #68): `case f(x):`, `case x > g(y):`, and `case f(a), g(b):` in a `switch` with a tag.
A case that Go does not reach does not run, so its calls and its indexes cannot panic in the model either.
In a case with a list, Go checks the expressions from the left and stops at the first that matches; so does the model.
The tag is evaluated one time, before the cases.
Each case of a `switch` with a tag is the comparison `tag == case`, with the rules of `==` (issue #1142): a NaN matches no case, a case of a `switch` on an error is a sentinel (`case io.EOF:`), and a type that `==` rejects (two pointers that are not to a `//lean:heap` type, two values of an interface, an `io.Writer`, a struct with a float, a pointer, an error or a `time.Time` in it) is an error in a case too.
`case nil` is an error: write `if x == nil`.
A call in a case is an expression, so it has the rules of a call in an `if`: a call that writes a slice or pointer argument is an error there.

## Recover

Another function can start with a `defer` of a function that calls `recover()`. go2lean then proves what the other function returns after a panic.

```go
//lean:requires e != nil
//lean:ensures e != nil && (*e == nil) == (old(*e) == nil && !panicking())
func recoverBlock(e *error) {
	if r := recover(); r != nil && *e == nil {
		*e = ErrShort
	}
}

//lean:ensures len(src) > len(dst) ==> err != nil
func Copy(dst, src []byte) (n int, err error) {
	defer recoverBlock(&err)
	…
```

- **`//lean:on_panic e`** on a function that the body calls says when it panics. The proof of the caller goes on with the result, and with the panic and `e`. A call of a function with `//lean:may_panic` can panic for no known reason.
- **`go_verify_panic [F]`** is the tactic for a function that has `//lean:on_panic` or recovers. An index that is out of range, a division by zero or a nil pointer is a path of the proof there. `go2lean gen` writes it.
- **After a panic**, a result that the function writes only in a `return` is zero, as in Go.
  Each other named result, and all memory of a parameter that the function writes, is unknown: the proof must hold for each value.
  A slice parameter and an array keep their length, and a pointer that is not nil stays not nil.
  A field of a struct behind a pointer parameter keeps its value if nothing in the call assigns it, and it is a number, a string or a boolean, a `//lean:reads` slice, or a pointer of which each use reads a number, a string or a boolean behind it (`c.dict.table[h]`, but not `d := c.dict` or `&c.dict.n`).
  It is unknown if the function gives the parameter to a variable, a function value or another package, or if a trusted function takes an address in the struct.
  So the invariants of a loop say nothing after a panic.
- **A slice with no room past its length** panics at `s[lo:hi]` for `hi > len(s)`, and a contract can use that panic. go2lean knows it of two kinds of variables.
  The first is a variable with the statement `s = s[:len(s):len(s)]` in the outermost block of the function, if nothing names `s` before it, and nothing else assigns `s` or takes its address.
  The second is a parameter of an unexported function (not a method) that nothing assigns, if each use of the function in the package is a call that gives it such a slice.
  So a `//lean:on_panic` of that function is about the calls in the package, and not about one in a `_test.go` file.
  For each other slice, the proof shows that `hi` is at most `len(s)`.
- **An input or assembly** in the body is permitted.
  The model does not know how many inputs the body read before a panic.
  A call of a `//lean:trusted` function, also one in assembly, does not panic if its contract has no `//lean:on_panic` or `//lean:may_panic`: that is part of what you trust.
  What it could write is unknown after a panic.
  For assembly that is each slice and pointer that it gets, except a parameter that a `//lean:reads` line names.
- **A function literal** can be the deferred function (issue #1453):
  `defer func() { if recover() != nil { n = -1 } }()`. go2lean makes it a function of the package, as it does for a literal that the code calls (see "Variables around a function literal").
  It can set the named results. It can read each other variable that holds no slice, map or pointer and does not change after its declaration.
  Its contract is the comment directly before the `defer`, and the proof of the function around it knows only this contract:

  ```go
  //lean:ensures panicking() ==> n == -1
  //lean:ensures !panicking() ==> n == old(n)
  defer func() {
  ```
- **A return before the `defer`** does not run it. Before the `defer`, the function can have constants, and statements of the form `if c { return x }`, with no other statement in the block, that write no argument and do not use a named result. A panic there is not recovered.
- **A plain call** of a function that calls `recover` is permitted: `recover()` is nil in it.

These are errors:

- in the function that calls `recover`: a `recover()` that is not the first thing that the function does (`r := recover()`, `if r := recover(); …`, or on the left of the first condition), a second one, a use of its value other than `r == nil` and `r != nil`, and `recover` in a method, a generic function, a recursive function or a function literal that is not the call of a `defer`;
- in the function with the `defer`: a `defer` that is not its first statement (other than the returns above), a second `defer`, a deferred function of another package or with `//lean:trusted`, an argument that is not `&err` of a named result or a value with no memory, an argument that reads a named result (it is still zero there), an assignment to a named result that can hold a slice, a map or a pointer, or that has an array whose length the model does not know after a panic (an array of arrays), the heap, a package-level variable that changes, `sync`, and a call of a function of another package;
- in the function with the `defer`, in one with `//lean:on_panic`, and in a function that these use: another `defer`, except of `Unlock`, `RUnlock` or `Done` of a type of `sync` or of a function that calls `recover`. Go runs the deferred call after a panic too, where it can end the program (`os.Exit`), and the model does not run it;
- in the function with the `defer`, and in one with `//lean:on_panic`: what `//lean:may_panic` does not permit, because the model can panic there where Go returns: a recursion (#797) and `time.Unix`. Also a sort with a less function (#668), because the model does not know the slice after a panic in the sort. A slice expression can have an upper bound, and the proof shows that it is at most the length: `go_verify_panic` gives it a path of its own.
- in the function with the `defer`, in one with `//lean:on_panic` or `//lean:may_panic`, and in a function that these use: an operand that can panic to the left of a call that need not return, such as `p.n + f()`, `f(s[0], g())`, `x, y = p.n, f()`, and `p.next.n = f()` with a `//lean:heap` node (#1855). Go runs the call first, and the model goes from left to right, so the model can panic where Go ends the program or does not end. Put the operand or the call in a statement of its own. With `//lean:may_block` and only `//lean:may_panic`, it is permitted: the contract does not say that the function ends. A call need not return if it reaches `os.Exit`, `log.Fatal`, `flag.Parse`, a `for` loop other than a `range` of a value or a number and `for i := a; i < b; i++` (or `i > b; i--`) where `b` has only constants, local integers and lengths of local variables that the function does not change, a recursion, a function of `sync`, a channel operation, a function value, or a `//lean:trusted` function with a `requires` or a `may_panic` line. `time.Sleep` and a read of a file or of `os.Stdin` count as calls that return, as their models assume.

## Type switches on a type parameter

A method or function with a generic struct whose constraint is a union of integer types can choose code by its type:

```go
type position interface{ uint16 | int32 }

func (t *table[T]) next(src []byte) int {
	n := 0
	switch t := any(t).(type) {
	case *table[uint16]:
		n = search16(src, &t.hash)
	case *table[int32]:
		n = search32(src, &t.hash)
	}
	return n
}
```

The model of the function still covers all the types. It has one more instance, `[position T]`, which says which type of the union `T` is, and so has each function that calls it with a type parameter of its own. `position` is an inductive class with a constructor for each type. The default proof starts with `cases` on it, which gives a goal for each type, with no type switch in it.

In a case, the variable of the switch is the same pointer as the one outside, so a write in a case is a write to `t`.

- The switch is on `any(p)`, where `p` is a parameter or a local variable that is a pointer to a struct of the package with one type parameter. Each case has one type, that pointer for a type of the union. There can be a `default`, which cannot use the variable of the switch.
- The constraint is a type of the package with a name, and its types are basic integer types that differ in size or sign: `int` and `int64` are one type in Lean.
- A case that uses the variable of the switch cannot set it to another pointer, use the variable outside by another name, return, or have a loop or a function literal. Put such code in a function of its own.
- No case can have a `break` (other than at its end), a `continue`, a label, a `goto`, a `defer`, a `go` statement or another type switch.

## Labels and goto

go2lean rewrites `goto`, and `break` and `continue` with a label, to loops and conditions before it looks at anything else (issue #998).
The rules for shared memory, `defer` and closures are the rules for those loops.
The Lean model has the variables that the rewrite adds:
`jump` (which jump left a loop), `skip` (the label that the code goes forward to) and `label` (the label that the code goes on at).

- **`continue` and `break` of an outer loop**, and a `goto` out of a loop.
  The invariants of the loops that the jump leaves hold only until the jump.
  At the jump, the invariants of its target must hold: those of the outer loop, after its post statement for a `continue`, or those of the label.
  A `continue` must also make the measure of the outer loop smaller. go2lean writes these conditions; the proof has them for each jump.
- **A label that the code jumps back to** is a loop from the label to the end of its block.
  It needs a `//lean:decreases` directly before it, and can have `//lean:invariant` lines.
  So does each label after it in the same block that a `goto` names.
  The invariant must hold each time the code comes to the label, also without a `goto`.
  The measure must get smaller at each `goto` back, and must not get larger on the way to a later label.
  In the invariant, `entry(x)` is the value of `x` when the code first comes to one of these labels.
- **A label that the code only jumps forward to** needs no comment. If a `goto` in a loop names it, `//lean:invariant` lines before it say what is true at the jump.

These are errors:

- a `goto` back to a label in an inner block (a case of a `switch`, the body of an `if`), if the code can go on after that block. Each path from the label must end with a `return`, a `goto`, or a `break` or a `continue` of a loop around it. If not, put the code in a function. The body of a loop and of the function have no such rule;
- a variable that is declared after one label and used after a later label of the same loop: declare it before the first label;
- two labels before one statement, if a `goto` names the first one;
- a `break` with the label of a `switch` or a `select`;
- a `continue` of an outer loop whose post statement writes a field or an element, or calls a function;
- a jump from an inner loop to a loop whose measure reads the heap (`length(p)`);
- a label in a function literal, and in the code of a `//lean:system` function.

## Loops

**The measure of a counting loop** (issue #1829).
A `for` loop needs a `//lean:decreases` line, but go2lean supplies the measure of a loop that counts:

| Loop | Measure |
|---|---|
| `for …; i < e; i++` | `e - i` |
| `for …; i <= e; i++` | `e - i + 1` |
| `for …; i > e; i--` | `i - e` |
| `for …; i >= e; i--` | `i - e + 1` |
| `for i < j { …; i, j = i+1, j-1 }` | `j - i` |
| `for v > c { …; v /= k }`, also `v >>= k`, `v >= c`, and `v != 0` for an unsigned `v` | `v` |
| `for v != 0 { …; v /= k }` for a signed `v` | the absolute value of `v` |

The step can be another positive constant (`i += 2`, `i = i - 3`), and a post statement can change more variables (`i, j = i-1, j+1`).
In Go `i += 2` can wrap, and then the loop may not end: for `i < len(x)` or `i < n` the proof needs a `//lean:requires` line, such as `len(x) < 1000`, or an invariant.
For a constant `e`, and for `i -= 2` with an `e` that is not near the smallest number, `go_verify` proves it.
For `v /= k`, `c` is a constant that is not negative (and not 0 for `>=`), and `k` is a constant of 2 or more.
go2lean knows no measure for `i+8 <= len(x)`, `i != e` or `i *= 2`.
It knows none for `v != 0` with `v >>= k` and a signed `v` either, because -1 stays -1.
A loop that scans has a measure too: each path of the body that gets to the next pass goes forward (`i++`, or `i += 5` and then `i--`), and each other path leaves the loop with `break` or `return` (`if digit(b[i]) { i++; continue }` and then `break`).
A path that leaves the loop can change `i` in any way.
An inner `for` can move `i` too, if its condition has a bound of `i` and its steps all go toward `e` (`for ; i < len(s) && s[i] != '"'; i++ {}`).
Then go2lean also supplies what the proof needs to know of the inner loop: `i` does not go back, and it is not past the bound by more than the steps of one pass.
For a bound that is not a constant the contract must say that it is not near the largest number (`//lean:requires len(s) < 1000000`), as `i` can wrap.
In place of an index, each path can cut a slice or a string `b`, a variable of the function: `b = b[k:]`, `b = b[x+k:]` or `b = b[:len(b)-k]` with a constant `k` of 1 or more, also in a `for` with no condition.
The measure is then `len(b)`.
The condition can also have more parts (`i < e && x[i] != 0`), and the step can be a statement of the body, if the loop has no post statement and its body has no `continue` and no `goto`.
Here `e` is a constant, a variable, a field, the `len` of one that is not a map, or a sum or a difference of these.
Lean proves the measure, as one that you write, so go2lean supplies none if the body can change `i` or something that `e` reads: an assignment, its address, a method with a pointer receiver, or a pointer that a call gets.
A write of an element (`x[i] = 0`) does not change `len(x)`.
A variable of the package in `e` is not permitted, because another function can change it.
The model has a comment at such a loop, and a `//lean:decreases` line before the loop replaces the measure.
If a call in the body gets the slice of the bound and writes it (`for i := 0; i < len(x); i++ { g(x) }`), the proof needs an invariant that says what `len(x)` is, also with a line of your own.

In a package with contracts, this is so only for the code that a contract uses.
Other code with such a loop is left out of the model, as before, so that a new version of go2lean does not ask you for an invariant there.
A package with no contracts that another package of the program imports is the same: nothing in it has a contract, so a call of such a function from the importer is an error that names the loop.
A `//lean:` line in the doc comment of the function, or a `//lean:decreases` line before the loop, puts it into the model.

In `//lean:invariant` of a `range` loop, `iterations()` is the number of iterations that are done. At a `break` it already counts the pass that breaks: with `s++` at the end of the body, `s == iterations()` is false there, because `iterations()` is `s+1`.

An invariant must hold before the loop, after each pass, and at a plain `break`.
At a `break` it speaks of the values that the variables have there, without the post statement.
If a fact does not hold at a `break`, give the invariant the condition under which it holds (`!found ==> i <= n`), or make it a fact that is true at both ends.
If it holds only when the loop has ended, use `ended() ==> …` (see [contracts.md](contracts.md)).
An invariant need not hold at a `return` in the loop, if the function has no `defer` or if a deferred function recovers (see below).
At a jump to an outer loop or out of it (`continue outer`, `break outer`, a `goto`), the invariants of the loops inside the target that the jump leaves need not hold: the invariant of `outer` itself must hold at `break outer`, and at `continue outer` after the post statement (see "Labels and goto").

**Range over a call** (issue #68). `for i, v := range f(x)` calls `f` one time, before the loop, as Go does, and the loop reads the slice, the array, the map or the string that it gives (or a part of it, `f(x)[1:]`).
In Go the loop reads the elements from the memory of the result at each pass, and in the model from the value of the result.
These differ only if the result shares memory with an argument (`t.Items()`, where `Items` returns `t.items`) and the body writes it.
So these are errors when the result can share memory with an argument (the check of "Copies that share memory" finds this): a write in the body to the memory of the argument (`t.items[1] = 9`, `fill(t.items)`, `delete(t.m, k)`), and, if the value can share memory (a pointer, or a slice, a map or a struct with one), a write through the value (`v.x = 1`, `v.Set(1)`) or a use of it, or of a part of it, that can share memory, other than `==`, `!=`, `len` and `cap` (`q := v`, `t.last = v`, `return v`).
A read through the value (`v.x`, `v.items[0]`) is not an error.
The result of a function of the standard library (`strings.Fields(s)`) is new memory, so its loop has no such rule.

**Writes in a range loop** (issue #131). Go evaluates the range expression one time, before the loop.
Then it reads the elements of a slice from the memory of the slice at each pass, the elements of an array from a copy of the array, and the entries of a map from the map.
The model reads the elements of a slice variable from the variable at each pass, and the elements of any other range expression from a copy of its value before the loop (an array, a field `t.items`, `t.in.items`, `t.p.items`, the result of a call).
A copy of a slice in the model does not see a write to its memory, so these are errors in the body of the loop:

- a write to the memory of the elements of a range over a field or another place that is not a slice variable:
  `t.items[1] = 9`, `set(t.items, 9)` (a call that writes its argument), `t.Reset()` (a method whose summary writes the field), `t.items = slices.Insert(t.items, 0, v)`, and, for the elements of an array or a slice of pointers, a write through them (`t.ptrs[1].x = 9`, `t.arr[1].x = 9`).
  A write of the element at the index of the pass, with no pointer between, is not an error:
  Go has read that element, and a later pass reads another (`for i, v := range t.items { t.items[i] = 2 * v }`, `t.ps[i].p = q`).
  Nor is a new value of the place itself (`t.items = nil`), or a write of an element of an array (`t.arr[1] = 9`):
  Go and the model go on with the old value;
- a new value of a slice variable (`a = a[1:]`, `a = append(a, v)`), an append to it, and a call of an append function on it (`slices.Insert`, `slices.Delete`).
  A write of an element of the variable (`a[1] = 9`, `set(a, 9)`) is seen at the next pass in both.
  If the value of the loop can share memory (a pointer), a write past the element (`a[1].x = 9`, `setN(a[1], 9)`) is an error too: the value can be the same pointer, and Go sees the write through it;
- a write of an entry of a map, or a `delete`, also by a call (`setM(m)`, where `setM` writes `m[k]`);
- if the value of the loop is a pointer, a write through it (`v.x = 1`, `v.Set(1)`, `setN(v, 1)`, `q := v; q.x = 1`), for any range expression whose elements are not new memory.
  In Go the value points to the memory of the element, and the model has a copy.
  In a function that writes through a pointer, a copy, a store, a return or another use of the value that can share memory is an error too, as for a copy of a pointer (`t.last = v`).
  A read through the value (`v.x`, `get(v)`) is not an error.
  A struct, a slice or a map value has the rules of "Copies that share memory" above.

Write the element through its index instead (`for i := range t.ptrs { t.ptrs[i].x = 1 }`), or write after the loop. The loop holds that memory until it ends, also if the body gives it another place: after `t.a, t.b = t.b, t.a` in a loop over `t.a`, or after `x := t.a; t.a = nil`, or after `t.l = t.l.next` in a loop over `t.l.next.xs`, a write of an element through the new place is an error, unless it is the element of this pass (issues #2018 and #2027). The checks are in `checkRanges` (`internal/translate/copyshare.go`), for a write that names the place of the loop, and in `laterPass` (`internal/translate/paircheck.go`).

**Range over a function** (`iter.Seq`, `iter.Seq2`, and `func(yield func(…) bool)` of Go 1.23) has a model only for the iterators of the standard library that loop over a value (issue #45):
`slices.All(s)`, `slices.Backward(s)`, `slices.Values(s)`, `maps.All(m)`, `maps.Keys(m)`, `maps.Values(m)`, `strings.SplitSeq(s, sep)`, `strings.SplitAfterSeq(s, sep)`, `strings.FieldsSeq(s)` and `strings.FieldsFuncSeq(s, f)`.
Each yields the elements of one value in a fixed order, with no effect and no panic, and stops when the body breaks, so a loop over it is the same loop over the value (`for v := range slices.Values(s)` is `for _, v := range s`; `strings.SplitSeq` is `strings.Split`), and the checks of that loop hold, as the writes of the body to the elements of the slice or the entries of the map, and the writes through the value.
`slices.Backward(s)` starts at index `len(s)-1` and reads the current element before each iteration.
Use `iterations()` to count completed iterations in an invariant.
The backward form is available in ordinary functions.
The translator makes this rewrite on the syntax tree before any check (`internal/translate/seqrange.go`); `run-diff` compares it with Go (`internal/diff` test `TestSeqRanges`).
`for line := range strings.Lines(s)` and `for c := range slices.Chunk(s, n)` become a loop in the Go source, before any check (`internal/translate/stdloop.go`).
The first one is the loop over `strings.SplitAfter(s, "\n")` that stops at an empty part, which can only be the last one.
So an invariant of it can say `n <= iterations()`, but not `n == iterations()`: at the end, `iterations()` can count the empty part too.
The second one is a loop over the index of `s`, where each chunk is `s[i:j:j]`, so the rules for a part of a slice apply (see "Shared memory").
Like Go, it panics if `n < 1`, so a proof needs `n >= 1`, and it cannot use `iterations()`.
Neither can have a `defer` in the body, and `slices.Chunk` can have no label on the loop.

**An iterator that you write (issue #1750)** works in `for x := range l.All()`, if `All` is a function or a method of the same package that is only `return func(yield func(T) bool) { … }`, and in `for x := range l.Walk`, if `Walk` is the iterator itself.
The body of the loop is the function literal that the iterator gets, and the rules of a literal that is an argument apply (see "Function values"): the models are `F_AllIterWith`, the copy of the iterator, and `F_AllIterFunc`, the body.
The `//lean:` lines directly before the loop are about the body, where `result` is false if the loop stops, and the ones with `callee` are about the copy of the iterator:

```go
total := 0
//lean:callee requires total == 0 && 0 <= n && n <= 100
//lean:callee ensures total == n
//lean:callee invariant total == i && i <= n
//lean:requires 0 <= total && total <= 1000
//lean:ensures total == old(total) + 1 && result
for range UpTo(n) {
	total++
}
```

The iterator can only call `yield`, or give it to a function that does the same, and it has no `defer`, `go` or function literal.
Go panics if an iterator calls `yield` again after the loop stopped.
So for a loop with a `break` or a `return`, each call in the iterator must be `if !yield(x) { return }`, or its last statement.
The body can have `continue`, `break` and `return`, but no label, `defer` or `recover`.
In a package with no contract at all, a function that gives an `iter.Seq` is itself an error, because go2lean translates each function then: add a contract to the code that you want to prove.
A body that changes no local variable around the loop and has no `return` stays a function value, so the iterator has a model for every `yield` (`AllIter`) and not a copy for the loop, and the loop can have no `callee` lines.
These stay errors: a loop where the program declares a `true` or a `false` of its own (issue #1821), a generic iterator, one of another package, `for x = range` with a variable of the code around it, a `return` in a function with named results, a variable or parameter of type `iter.Seq`, and the others.
Go calls the iterator with the body of the loop as `yield`; the body is a function that changes the variables around it (`n += v`) and that returns false at a `break`.
A function value of the model has the values of the variables that it uses when it is made, and cannot change them (see "Function values"), so the model has no sound form for the body.
A model would need functions that are generic in their monad, or a state that the yield function passes on; PLAN.md 8.54 has the choices.
(`slices.Collect`, `slices.Sorted`, `slices.SortedFunc` and `slices.SortedStableFunc` of a call of `maps.Keys`, `maps.Values` or `slices.Values` have models too: see the table above.)

A `return` in the body of a loop becomes `ret := some v` and `break` in the model, and the function returns `v` after the loop.
The translator adds to each loop invariant that a value in `ret` satisfies the contract (`//lean:ensures`), so the proof of the return is at the `return`.
Your own invariants of the loop hold only until the return: they need not be true at the `return`, where the code can have found the element that ends the search, or can have written a parameter (`*p = i; return true`).
This needs a function with no `defer`, or one with a deferred function that recovers.
With one that recovers, the value must satisfy the contract at the `return`, before the deferred function runs.
If the contract is true only because the deferred function also writes the result when there is no panic, the proof fails: set a variable, `break`, and return after the loop.
In a function with another `defer`, such as `defer mu.Unlock()`, the model returns inside the loop: your invariants must be true at the `return`, and they cannot name the value, so the proof does not know that it satisfies the contract.
Set a variable, `break`, and return after the loop (see `DigitSum` in `examples/parse`).

## Recursion

A function that calls itself, directly or through other functions of its package, needs `//lean:decreases e` in its doc comment, as a `for` loop needs it before the loop (issue #797).
`e` is an integer expression of the parameters, with their values at the call.
In a set of functions that call each other, each function has its own `e`, and the measures of all of them are compared: for `Even` that calls `Odd` with `n-1`, and `Odd` that calls `Even` with `n`, use `2 * n` and `2*n + 1`.

```go
// Sum returns 0 + 1 + … + n.
//
//lean:requires 0 <= n && n <= 1000000
//lean:ensures  2 * result == n * (n+1)
//lean:decreases n
func Sum(n int) int {
	if n == 0 {
		return 0
	}
	return n + Sum(n-1)
}
```

- **The model.** Each recursive call asks if the measure at the call is less than the measure of the function that makes it (a negative measure counts as 0). If it is, the model makes the call, and this is Lean's proof that the definition ends. If not, the result is `F.notDecreasing`, an opaque value: the model does not say what Go does.
- **The proof.** The contract says that `F.notDecreasing` is not reached, so the proof has to show that the measure gets smaller at each recursive call.
  A wrong measure can't make the model wrong; it makes the proof fail.
  `gen` writes the start of the proof: an induction on a bound of the measure, for all the functions of the cycle together (`F.correct_below`), where `ih` is the contract for the recursive calls.
- **`run-diff`** reports a call that reaches `F.notDecreasing` as a result that the model does not know, not as a difference.
- **`//lean:may_panic`** is an error on a recursive function, and on a function that reaches one, also in another package, through the `MarshalText` that `json.Marshal` calls, or through `err.Error()` (which can call each `Error` method of the program). Its proof can ignore a panic, so it could ignore a call that does not end. `//lean:on_panic` and a deferred `recover` are the same.

These are errors: a recursion through a function value, an interface method, a deferred call, a `go` statement or the `MarshalText` that `json.Marshal` calls; a cycle with a `//lean:trusted` function, a function with no parameters, or an `Error` or `Unwrap` method of an error type; a method that calls a function of its cycle with the name of a method or a field of its type (`T.Eval` and `Eval` that call each other: Lean has no name for that function there, so rename one); and a recursive function that uses `//lean:heap` nodes or package-level variables that change, or that reads an input.
A function with type parameters can call itself only with the same type parameters (`F(x, n-1)` in `F[T any]`), and not if a constraint has a union; in a cycle of more functions, they have the same type parameters, with the same names and constraints.
A function literal that calls itself (`var f func(int) int; f = …`) needs the measure in the comment before it (see "Function values").
A pointer with one owner is fine: `//lean:decreases length(p)` is the measure of a recursion along a linked list, and of one into both children of a tree (`1 + max(Height(t.l), Height(t.r))`): it is the number of nodes.
The children can be in a slice (`for _, c := range t.kids { s += Sum(c) }`): the default proof knows that each element of `t.kids` has fewer nodes than `t`.

**With `//lean:heap` nodes or package variables that change (issue #1566).** The measure can read them: it is the value at the call.
A recursion down a tree can use a field of the node, and one along a list can use its length:

```go
//lean:requires p.isTree()
//lean:decreases p.Height
func (p *Node) Find(v int) (*Node, bool)

//lean:decreases length(p)
func Double(p *Item) int // calls Double(p.Next)
```

- The measure of a call is that of the state just before the call, and it must be less than that of the function at its own call.
  So a write before the call counts (`calls--` with the measure `calls`).
- The code can have a cycle of nodes, where such a recursion does not end. The proof excludes it: say in the `//lean:requires` lines what makes the measure smaller, for example with a `//lean:def` function that says that each child has a smaller `Height`.
  Say it of the nodes that `p` reaches, and not of each address: an address with no node reads as the zero value, so a condition on all of them can be false in each heap, and the contract says nothing then. A caller that has to prove the condition shows that it can be true.
  A number of levels, `d` in `Insert(p.L, v, d-1)`, needs no such condition.
- For a `//lean:heap` node, `length(p)` follows the one field `f` that the recursive calls pass (`F(p.f)`). With two of them (`p.L` and `p.R`), it is an error, as the nodes can have a cycle.

See `examples/recursion/tree.go`.

## Loops that need not end

A loop that polls, or that ends for a reason that no one can prove, has no measure. With `//lean:may_block` in the doc comment of the function (issue #1140), its `for` loops need no `//lean:decreases`, and the contract is weaker: *if* the function returns, then the `ensures` lines are true.

```go
//lean:may_block
//lean:ensures result == 1
func Collatz(n int) int {
	for n != 1 {
		if n%2 == 0 {
			n = n / 2
		} else {
			n = 3*n + 1
		}
	}
	return n
}
```

- **The model.** A loop with no measure gets an unknown number of turns, `loopBound`, and the model stops with `GoError.blocked` after them. The contract permits that stop (`fun e => e = .blocked`) and no panic. The invariants are as for any loop, and a loop with a `//lean:decreases` is proved to end, as in any function. `loopBound` is `opaque`: a proof that needs its value fails.
- **The callers.** A function that calls one with the directive needs it too, also a `//lean:trusted` or `//lean:may_panic` function, and also when the function is in another package.
- **With `//lean:trusted`** the contract is an axiom: if the function returns, then the `ensures` lines are true.
  Use it for a function that waits for something outside the program, such as a reply from the network.
  Where another goroutine can change memory that a caller reads while the function waits (on a channel, or with a mutex that it lets go of), the call is an error in the forms that go2lean sees: see "A lock or a wait" below.
  A call of the library is trusted not to wait for a goroutine of the same program that changes this memory ([the assumption](trust.md)).
  The concurrency of a trusted body with the data of another module is not checked ([the assumption](trust.md)): go2lean finds the plain forms of a wait there, see "A wait in another module" below, and no more.
- **With `//lean:may_panic`** the contract permits both.
- **`check`** prints each function that has the directive. `contracts.lock` has the line, and a new one fails `check`.
- **`run-diff`** and **`refute`** use 10000 turns. A call that needs more does not run in Go: it is a result that the model does not know, and no counterexample.

A function with the directive can only be called by its name, in a statement of a function with the directive.
These are errors: its use as a function value, in a function literal, in a `defer` or in a `go` statement; a call of an interface method that can be a method with the directive; and the directive on a recursive function, on a method that the standard library can call (`String`, `Error`, `Less`, `Read`, `MarshalText` and others), on an `init` function, on a function that recovers a panic or has `//lean:on_panic`, or on a function of a `//lean:system` program (its proofs are about each run, also one that does not end).
A loop in a function literal always needs a measure, and so does a label that a `goto` jumps back to.
The directive is also an error on a function where nothing needs it.

**One statement, one order.** Go does not say if a call comes before an index, a division, a nil check or another check of the same statement:
`xs[i:][0] = f()` panics for a wrong `i` before the call.
If `f` can block, the model would wait there and say nothing about the panic.
So a statement that has a call that can block and another operation that can panic is an error (`xs[i] = f()`, `p.n = f()`, `a / b + f()`, `g() + f()`, `m[k] = f()`).
Make the call in a statement of its own: `v := f()` and then `xs[i] = v`.
It is not an error if one needs the result of the other (`f(xs[i])`, `xs[f()]`), or if they are on the two sides of `&&` or `||`, or with `//lean:may_panic`, whose contract permits the panic.
The expressions of a `switch` count as one statement.

Outside a `//lean:system` program, `select` and the operations of a channel are still errors ([#1125](https://github.com/kitproj/go2lean/issues/1125)).

## Input, output, exit and mutexes

These models are in `lean/Go2Lean/Sys.lean`.

- **Output is an effect that a proof does not depend on.**
  The model omits the text sent to an external sink.
  Arguments are still evaluated and can panic.
  An argument can be of any type that the translator knows.
  `args...` is one opaque argument. For `fmt.Print`, `fmt.Println`, `fmt.Printf` and `log` output, use a statement or `_, _ = call`.
  `fmt.Fprint` and `fmt.Fprintln` to an opaque writer are not in this class: see "Writes with results".
  The output of `log` and of a `*log.Logger` is not in this class either: see "Logger" below.
- **Writes with results** ([#462](https://github.com/kitproj/go2lean/issues/462)).
  `w.Write(p)`, `w.WriteString(s)`, `io.WriteString(w, s)`, `io.Copy(w, r)`, `fmt.Fprint(w, …)`, `fmt.Fprintln(w, …)` and `fmt.Fprintf(w, …)` on an opaque writer (a parameter of type `io.Writer`, `os.Stdout`, `os.Stderr` or a file) give a fresh count and error on every call, even when the statement drops them.
  The call can panic or exit, so the function runs in `GoIO` and needs `//lean:may_panic` for a proof.
  A write to a `strings.Builder`, a `bytes.Buffer` or a reader keeps its own model.
  `io.MultiWriter(a, b)` of opaque writers, given one by one, is a new opaque writer: a write to it has the same unknown outcome.
  A slice (`io.MultiWriter(ws...)`), a buffer, a builder and a writer of the package are errors.
- **Writers and readers.** The type `io.Writer` is an opaque `Go2Lean.Writer`, and `io.Reader` is `Go2Lean.Reader`.
  A value of them comes from a parameter, or from `os.Stdout`, `os.Stderr` and `os.Stdin` (`*os.File`, which is never nil in the model).
  `w == nil` and `w != nil` of an `io.Writer` are inputs, as `s == nil` is for a slice (`Std.writerIsNil`): each comparison gives a new value that a proof does not know, so the proof holds for a nil writer and for one that is not nil, and it cannot show that two comparisons of one writer agree.
  They are errors in a contract, a function literal and the value of a package-level variable.
  `nil` as an `io.Writer` value stays an error.
  All other `==` and `!=` on writers and readers are errors, also `r == nil` of an `io.Reader`, the comparison of an array or a struct with one in it, and in a contract too:
  `w == os.Stdout` compares the type and the address, and the model has no address of a writer.
  The same holds for a `*os.File` and a `*log.Logger`, and their zero value is an error: a nil `*log.Logger` panics in Go when it writes, and the logger of the model does not.
  A `strings.Builder` or a `bytes.Buffer` is a writer only as the first argument of `fmt.Fprint*` (see "Strings.Builder and bytes.Buffer").
  A `*bytes.Buffer`, `*strings.Reader` or `*bytes.Reader` as an `io.Reader` is permitted only for a new reader (`strings.NewReader(s)`, `bytes.NewReader(b)`, `bytes.NewBuffer(b)`, `bytes.NewBufferString(s)`): the model does not know what an `io.Reader` gives (see "Readers").
  A value of another type (a `bytes.Buffer`, or a type of the package with a `Write` method) as an `io.Writer` is an error: its `Write` method would run in Go.
  `os.Stdout == nil` and the zero value of an `io.Writer` are errors.
- **Exit.** `os.Exit(code)` and `log.Fatal*` stop the model with `GoError.exit`: no deferred call runs, as in Go.
  The differential test runs a call that ends the process in a child process and compares its status with the code (modulo 256, as the operating system keeps it).
  A function that can reach one needs `//lean:may_panic`; then its postcondition is true if it returns.
  A new keyword was not needed, because an exit is not a normal return, as a panic is not.
- **Inputs.** `os.Getenv(key)` is `envText key`, `flag.String(name, …)` is a pointer to `flagText name`, and `flag.Int` and `flag.Bool` are the same with `flagNumber` and `flagSwitch`.
  They are `opaque` functions of the key or the name, so a proof cannot use a value, and the model gives the same value for the same name.
  This is true if the program does not change its environment or flags (`os.Setenv` does not change what `os.Getenv` gives: see "Files, the environment, flags, loggers and sync.Once").
  `time.Now()` is `nowTime` of a tick, an `opaque` value, so no proof can learn it (see "Time").
- **Stack addresses.**
  A direct `runtime.Callers(skip, pc)` takes a fresh input in `GoIO` for the return addresses after the requested skip.
  The model copies at most `len(pc)` addresses into the writable destination and returns the number copied.
  It preserves the length and all entries after that prefix, including the whole slice when the count is zero.
  The proof cannot infer the call stack, the number of available frames or the identity of an address.
  Use a qualified call, including with a renamed import.
  An unqualified call through a dot import, a call in a function literal and a destination with unsupported aliases are rejected.
  `runtime.CallersFrames` is outside this model.
- **Function metadata.**
  A qualified `runtime.FuncForPC(pc)` takes a fresh input and may return nil.
  Use its result immediately or bind it to a fresh local with `:=`.
  Compare it only with nil or call `Name` or `FileLine` directly.
  A nil receiver gives the empty name and panics on `FileLine`.
  Check for nil before calling `FileLine`, since its proof rule requires a non-nil handle even with `//lean:may_panic`.
  Each non-nil result has its own unknown name and mapping from PCs to file and line pairs.
  There is no pointer identity, transfer to another variable, return of the handle, or support for `Entry` or lookup in a function literal.
- **The world of the inputs** (issue #138).
  `time.Now`, `time.Since`, `time.Until`, `os.Open`, `os.Create`, `os.OpenFile`, `os.ReadFile`, `os.WriteFile`, `os.Stat`, `os.Chdir`, `os.Chmod` (with a constant mode), `os.Remove`, `os.RemoveAll`, `os.Mkdir`, `os.MkdirAll`, `os.MkdirTemp`, `os.Getwd`, `os.Getuid`, `os.Getgid`, `filepath.Glob`, `exec.LookPath`, `debug.Stack`, `runtime.Callers`, `runtime.FuncForPC`, `f.Close()`, `f.Sync()`, `r.Read(p)` of an `io.Reader` or an `*os.File`, `io.ReadAll` of an `io.Reader`, and `WriteTo(w)` and `io.Copy(w, …)` of a `bytes.Buffer`, `strings.Reader` or `bytes.Reader` (the possible panic, count and error of the writer) are inputs:
  Go can give two values for two calls with the same arguments.
  Their models run in `GoIO`, which is `StateT World GoM`: the world counts the inputs that the program has read, each call takes a new tick, and its value is an `opaque` function of the tick and the arguments.
  So no proof can equate two calls. A function that calls an input, or a function of the program that does, runs in `GoIO` too; its contract is `⦃ fun _ => P ⦄ F args ⦃ fun result _ => Q ⦄`, which holds for each world at the call, and a loop invariant takes the world (`invariant done _w =>`), which no contract names.
  `go_verify` proves such a contract as it proves one in `GoM`.
  An input is an error in a function literal, an init function and the value of a package-level variable, and so is a function or a method that reads one as a function value, a method that reads one behind a call through an interface, and an `Error` method that reads one: their Lean terms are in `GoM`.
  The environment (`os.Getenv`, `os.LookupEnv`, `syscall.Getenv`, `os.Environ`, `os.Setenv`), the flags, `os.Args`, `runtime.NumCPU` and `runtime.Version` are not inputs: they have one value for the run.
- **Mutexes.** `sync.Mutex` and `sync.RWMutex` have no state.
  `Lock`, `Unlock`, `RLock` and `RUnlock` do nothing, with `defer` too (the receiver is evaluated at the `defer`).
  In Go, a second `Lock` of a locked mutex waits forever (a deadlock) and an `Unlock` of an unlocked one is a fatal error; the model does not have them.
  So the translator follows each mutex on every path of a function (`if`, `switch`, `select`, loops, `break`, `continue`, a `return` and a `panic` with their deferred calls), and rejects the function if, for each state that the mutex can have when the function starts, a path has a misuse:
  - *The misuses.* A `Lock` of a mutex that is locked or read-locked, an `RLock` of one that is locked, an `Unlock` of one that is not locked and an `RUnlock` of one that is not read-locked, also in a deferred call. An `RLock` counts as a misuse too if a caller has a read lock (package `sync` does not permit it), so `rw.RLock(); rw.RUnlock(); rw.RUnlock()` is an error.
  - *A path is a path of the statements.* go2lean does not compare conditions, so it rejects `if a { mu.Lock() }; if a { mu.Unlock() }`, which is right in Go: put the code between the two in one `if a`, or in a function of its own. A `goto`, and a `break` or a `continue` with a label, count as conditions too.
  - *The start.* A caller can hold a mutex that is a parameter, a field or a package-level variable, so a function that only unlocks what its caller locked (`func unlock() { mu.Unlock() }`) is accepted: its proof is right only for a caller that holds the mutex.
    The mutex of a new value (`var mu sync.Mutex`, `var s S`, a named result, `T{…}`, `&T{…}`, `new(T)`, `make([]T, n)`, also in a field or an element: `p.s = &S{}`, `[]*S{&S{}}[0]`, and a `range` over such a literal) is not locked, until the function calls a function after the value escapes: an argument, a store, a call of a method with a pointer receiver or a function literal with it.
    A deferred call runs at the return, so it does not count as such a call.
    So `mu := &sync.Mutex{}; defer mu.Unlock(); defer lock(mu)` is an error too, though it is right in Go: go2lean does not look into `lock`, and a call that locks nothing would hide the wrong `Unlock` (issue #1353).
    Call `mu.Lock()` in the function. So `s := &S{}; s.mu.Unlock(); return s` is an error, and `s := &S{}; lock(s); s.mu.Unlock()` is accepted.
  - *A copy or an overwrite.* An assignment, a `var`, a composite literal, a `range` (its key too: `for k := range m` with a mutex in the key type), a conversion (`S(s)`, `any(s)`), a type assertion, a type switch, `x, ok := m[k]` or an argument that copies a value with a mutex in it is an error, as in `go vet`.
    So is a slice or a map of such values in a call of a builtin function or of the standard library (`append(xs, ys...)`, `copy`, `clear`, `slices.Clone`, `slices.Reverse`), but for `len`, `cap`, `delete` and `xs = append(xs, S{…})`.
    A write of a new value to a locked mutex unlocks it (`*s = S{}`).
  - *Elements.* `xs[i].mu` is one mutex while no variable in the index changes.
    A call of a method of `xs[j].mu` between the `Lock` and the `Unlock` of `xs[i].mu` is an error, because `i` and `j` can be equal.
    An index with a call other than `len` (`xs[f(i)].mu`), and a write of a variable in the name of a mutex (`i` or `xs` here) while the function holds it, or after a `defer` of its method, are errors.
  - *Not found, through another function.* A helper or a function literal that locks a mutex that the caller holds, that overwrites the struct of a locked mutex (`reset(s)`), or that changes a pointer or an index in the name of a mutex; an `Unlock` of a mutex that no caller holds; a locked mutex in a result that is a copy (`return *s`) or in a value receiver; a misuse of a new value after a call that could have locked it.
  - *Not found, in one function.* One mutex with two names: `b := a[:]`, `p.s = s`, a pointer in two fields or in two elements, and two pointer parameters that are equal. After `p.xs = append(p.xs, S{})`, with a slice that a caller can have, a misuse of the new element by an index other than `len(p.xs)-1`. See `docs/trust.md`.

  This is the usual case for a type that has a mutex so that other goroutines can use it, while the function that is verified runs in one goroutine; use `//lean:system` to find a deadlock between goroutines. An embedded mutex (`c.Lock()` on a struct with `sync.Mutex` in it) and `TryLock` are errors.
- **Files, the environment, flags, loggers and sync.Once** (`lean/Go2Lean/Os.lean`).
  - *Files.* `os.Chdir(dir)` takes a fresh error input.
    Even after success, the model makes no connection between `dir` and later calls to `os.Getwd` or operations on relative paths.
    `os.Open`, `os.Create` and `os.OpenFile` give a `*os.File` (never nil in the model: in Go it is nil if the error is not) and an error.
    The error, the bytes of `os.ReadFile(name)` and `io.ReadAll(r)`, and the result of `os.Stat` are `opaque` values that a proof cannot use: the specs say only that the call does not panic.
    They are the values that Go gives for a file that does not exist (an error, no bytes), so a program that reads a name that no file has gives the same result in Go and in the model.
    Use `fi.ModTime()` on a fresh local from `fi, err := os.Stat(path)` after checking for success.
    A failed lookup gives a nil interface and the method panics.
    The proof rule requires a successful lookup even with `//lean:may_panic`.
    The result is the modification time in that snapshot, with the [UTC assumption](#time) of the time model.
    A direct `defer fi.ModTime()` or defer of another `FileInfo` method is rejected because a nil receiver panics at registration (#1838).
    All uses of `fi` must be direct calls of `Name`, `Size`, `IsDir` or `ModTime` outside function literals.
    The flags and the permissions of `os.OpenFile`, `os.Mkdir`, `os.MkdirAll` and `os.WriteFile` must be constants (they are not in the model).
    `f.Close()`, `f.Sync()`, `os.Remove`, `os.WriteFile` and the other functions that give only an error give an opaque error that the program can test (`if err != nil`).
    A call of `f.Write`, `f.WriteString` and `io.WriteString` is a statement (see "Output") because Go gives a count and an error that the model does not have.
    `defer f.Close()` is permitted (as for a mutex, the receiver is evaluated at the `defer`).
  - *Read.* `n, err := f.Read(p)` (an `*os.File` or an `io.Reader`; an `io.Reader` that the program supplies can panic: `Std.readerReadResult`, issue #593) has `p` as a variable or field that it writes (as `copy` would): the model gives `n` between 0 and `len(p)`, an error, and the new `p` with the same length.
    Any byte of `p` can change, even when `n == 0`, because [`io.Reader`](https://pkg.go.dev/io#Reader) permits the reader to use the whole buffer as scratch space.
    The same rules as for any call that writes a slice apply:
    `p` can be a part of a slice (`p[1:]`), and a function that reads into its parameter `p` gives it back to the caller (issue #141).
  - *Environment.* `os.LookupEnv(key)` is `(envText key, envSet key)`, `os.Environ()` and `os.Args` are `opaque` slices, and `os.Setenv` and `os.Unsetenv` give an opaque error.
    The model has no state for the environment, so `os.Getenv`, `os.LookupEnv` or `os.Environ` after `os.Setenv` or `os.Unsetenv` in the same function is an error (the model would give the old value).
    A loop can read a value written on a previous iteration, even when the read comes first in the source.
    With a `goto`, the check rejects any combination of these reads and writes in the function.
    A call in another function is not found (see `docs/trust.md`).
    `os.Getwd()`, `os.Stat` and the other calls that read the system are opaque.
  - *Local flag sets.* `flag.NewFlagSet(name, policy)` accepts a constant error policy.
    Its result and the zero value have no registered or set flags, no arguments and `Parsed() == false`.
    A `*flag.FlagSet` parameter can describe a populated set.
    Read it with `Name`, `Parsed`, `NFlag`, `NArg`, `Arg`, `Args` and `Lookup`.
    Compare `fs.Lookup(name)` with nil or read its `Name`, `Usage` and `DefValue` strings.
    You can use a short declaration such as `if f := fs.Lookup(name); f != nil { return f.Usage }`.
    Reading fields requires a non-nil result.
    The model represents a `*flag.Flag` only for these observations.
    The pointer cannot escape, be copied or be used to change the flag.
    A registered flag need not have been set.
    `Args()` shares the argument slice, so returning the view or writing through it is rejected.
    `Arg(i)` gives the empty string out of range and checks negative indices before accessing the receiver.
    Other reads require a non-nil receiver. Accessing the `Usage` callback is unsupported.
    A local set registers and parses in one idiom (issue #475):
    `fs := flag.NewFlagSet(name, flag.ContinueOnError)`, then `fs.IntVar`, `fs.BoolVar` and `fs.StringVar` with the address of a distinct local variable of exactly `int`, `bool` or `string` and a constant name and usage, as statements of the same block, then one `fs.Parse(args)` in that block (a statement, `err := fs.Parse(args)` or `if err := fs.Parse(args); …`).
    `args` is a variable that the function only reads or a literal.
    Go writes the default at the registration and writes every flag that Parse reached, including when Parse fails, and the model does the same.
    No other statement between the `NewFlagSet` and the `Parse` may use the set or a destination, the destinations cannot be used by a closure or have their address taken elsewhere, and the error is only compared with nil or `flag.ErrHelp` (`==` or `errors.Is`): its text is not modelled.
    `ExitOnError` and `PanicOnError`, a registration or Parse in another form, a pointer or global destination, and other flag types are rejected with the reason.
    The text that a failed Parse writes to `os.Stderr` is not modelled.
  - *Custom string flags.* In the local flag set idiom, `fs.Var(&x, name, usage)` accepts a distinct local `x` of a named string type `T` declared in the package.
    `String` must return `string(x)` for a value receiver or `string(*x)` for a pointer receiver.
    `Set(s string) error` must assign `*x = T(s)` and return `nil`.
    The type's method set must have no `IsBoolFlag` method.
    The registration is the only address-taking use of the destination.
    The check also covers implicit address-taking for pointer-receiver calls and method values.
    `Var` records the value at registration as `DefValue` and leaves the destination unchanged.
    If `Parse` reaches the flag, the destination receives the argument verbatim.
    An arbitrary `flag.Value`, a supplied set or destination, and the package function `flag.Var` remain unsupported.
  - *Flags.* `flag.Args()` is an `opaque` slice and `flag.NArg()` is its length, `flag.Arg(i)` is its element `i` or the empty string.
    `flag.Duration` is like `flag.Int`. `flag.StringVar(&x, name, value, usage)`, `IntVar`, `BoolVar` and `DurationVar` set `x` to the value of the flag `name`, as `flag.String` gives a pointer to it.
    The first argument must be `&x` where `x` is a local variable of the function: a pointer variable, a parameter or a field is an error (see the next item).
  - *Printing flag defaults.*
    A direct call of `flag.PrintDefaults()` assumes the original command line, built-in values and the default writer.
    It discards the text and ordinary write errors and takes a fresh input for possible failure on each call in `GoIO` (`//lean:may_panic`).
    A call in a function literal is rejected (#138).
    The check looks for uses of `flag.CommandLine`, `Var`, `TextVar`, `Func`, `BoolFunc`, `Lookup`, `Visit` and `VisitAll` in packages that can run together, including importers and their dependencies.
    These can expose mutable flags or install callbacks or writers.
    Even harmless references and shadowed names can cause a refusal.
    Replacing `flag.Usage` alone does not affect this call.
    The method on a local `FlagSet` remains unsupported.
  - *Registering flags and `flag.Parse`* (issue #527).
    Go panics when a flag name is registered twice, `flag.Parse` can end the program (status 2 for a bad argument, 0 for `-h`) and it changes the registered variables.
    So: the name of `flag.String`, `Int`, `Bool`, `Duration` and the `Var` forms must be a constant that no other registration of the package has, and the function that registers must run at most once as far as the package shows (`main`, `init`, a function with no call, or one call that is outside a loop and a function literal, in a function with the same property); the contract of a function that registers assumes a fresh set of flags.
    The result of `flag.String` is assigned to a variable, and `&x` of a `Var` form is a local variable of the function.
    A flag value is read only after a `flag.Parse()` statement of the same function that follows the registration (so not before it, and not if `Parse` comes first); it is not written, not passed on, not returned, and its pointer is read as `*p` only.
    `flag.Parse` can exit (`Std.flagParse` throws `GoError.exit` for an unknown reason), so a function that calls it needs `//lean:may_panic`.
    A method is not known to run once (an interface call or an instance of a generic type is not a use of it), so a registration in a method is an error.
    The flags are one set for the whole program, and the translator sees one package at a time, so a package that another package of the program imports cannot register a flag at all, in a function or in an init function (issue #602): its caller can run the function twice, or register the same name itself or through another package, and Go panics.
    Register the flags in package main and pass the values on as arguments.
    A package that no other package imports (`main`, or the one that you check alone) can register, and its contract assumes a fresh set of flags.
  - *Logger.* A `*log.Logger` (from `log.New` or `log.Default`) is a value that is never nil.
    It does not know its prefix, flags or output:
    `SetFlags`, `SetPrefix` and `SetOutput` do nothing, and a method that writes (`Print*`, `Fatal*`, `Panic*`, and the same functions of the package `log`) is an outcome in `GoIO` (`Std.loggerPrintlnResult`, `Std.logFatalfResult`, …, issue #606): the writer can panic or exit in `Write`, and then `Fatal*` ends with `GoError.exit` and `Panic*` with `GoError.panic`, so a function that can reach one needs `//lean:may_panic`, also for `Print*`.
    Ordinary write errors are ignored, as in Go.
    A `*log.Logger` in a struct is an error when the struct needs a zero value (the model has no nil `*log.Logger`), and so is `l == nil`.
    `The model has no state for a logger. `l.Flags()`, `l.Prefix()`, `log.Flags()`, `log.Prefix()` and `flag.NFlag()` are inputs (issue #462): another goroutine can call `SetFlags`, `SetPrefix` or `flag.Set`, so each call has a new value and the function runs in `GoIO`. `l.Writer()` and `log.Writer()` are inputs too (`Std.loggerWriter`, `Std.logWriter`): each call gives a new opaque writer, with no identity (comparing it is an error).
  - *Code that the program registers* (issue #1399).
    `log.Print` runs the `Write` of the writer that `log.SetOutput` got, and the model does not. go2lean finds each place that registers such code in the package and in the packages that it imports, also in an `init` function, through an interface or through a function value:
    `log.SetOutput`, `(*log.Logger).SetOutput`, `log.New`, `slog.SetDefault`, `flag.Var`, `flag.Func`, `flag.BoolFunc` and `flag.TextVar` (also of a `*flag.FlagSet`), `(*flag.FlagSet).SetOutput`, and an assignment to a variable such as `rand.Reader` or `flag.Usage`.
    A function that can run the code (`log.Print`, `log.Writer`, `flag.Parse`, a read of `rand.Reader`), itself or in a call, is an error if the code changes a package-level variable or the heap, or memory that other code can have.
    A package of the module that imports the checked one can register such code too, such as `main` (issue #1432). If a function of the package can run it, go2lean also translates each such package, and the function is an error if the code there changes the state of the package or of one that it imports, or memory of a type that the function gets.
    If it cannot read a package that has one of these names, that is an error too. A test is no such package, and go2lean does not look at the packages of another module, or at files with a build tag that is not set.
    A writer that changes only its own memory is accepted (`log.SetOutput(&counter{})`).
    Other code can have the memory if the package has a variable, or a function has an argument, with a type that can hold the writer, a part of it, or a value that it is a part of: after `log.SetOutput(&b.sink)`, a function that logs cannot have a `*Box`.
    A local variable that a function literal changes counts only if the function takes its address, and a value of the library, such as a `*bytes.Buffer`, counts as a writer of the program does.
    So if the package has `log.New(w, …)` or `log.SetOutput(w)` for a parameter `w`, a function that logs cannot have a `*strings.Builder` or a `*bytes.Buffer`.
    If the code has a function value, or gives one to other code (`strings.Map(f, s)`), go2lean takes it that the code can run each method and function literal of the program, and each function that the program uses as a value.
    The type of the value does not limit this, because `s.Scan` of a `bufio.Scanner` can run a `bufio.SplitFunc`.
    So go2lean can refuse a function that is correct.
    The writer can also be a library value that calls other methods of the program than `Write`:
    `io.NewOffsetWriter(w, 0)` calls `w.WriteAt`, and a `slog` handler calls the `Level` of its options. go2lean counts each method of the program with a name that an interface in the parameters or the fields of the library has, if the program uses that function or that field.
    If the library value has a value of the program in it, the methods of an interface that such a method gives count too, such as the `String` of the `net.Addr` that a `net.Conn` gives. A struct with no name counts as one of the library, and a field of type `any` (`tls.Certificate.PrivateKey`) counts as each method (issue #1437).
    A variable or an argument counts also if only functions with no contract use it: they have a model too.
    A program that sets `rand.Reader` cannot read it: the model of a read never panics.
  - *Code in another table of the library* (issue #1438).
    The rule is the same for a function that can run code of the program from one of these tables, itself (then it is a `//lean:trusted` function), in a call, or through the writer of `log`:

    | The program calls or sets | A function that can run the code uses |
    |---|---|
    | `expvar.Publish`, `(*expvar.Map).Set` | `expvar.Get`, `expvar.Do`, `expvar.Handler`, `v.String()` |
    | `image.RegisterFormat` | `image.Decode`, `image.DecodeConfig` |
    | `crypto.RegisterHash` | `crypto.Hash.New`, `crypto/rsa`, `crypto/tls`, `crypto/x509` |
    | `sql.Register`, `sql.OpenDB` | `database/sql` |
    | `RegisterCompressor`, `RegisterDecompressor` | `archive/zip` |
    | `rpc.Register`, `rpc.RegisterName` | `net/rpc` |
    | `http.DefaultClient`, `http.DefaultTransport`, a field of a `http.Client` or a `http.Transport` | `http.Get`, `Head`, `Post`, `PostForm`, a method of a `http.Client` or a `http.Transport`, `httputil` |
    | `http.Handle`, `http.HandleFunc`, and the methods of a `http.ServeMux` | a `ServeHTTP` of `net/http`, or of an interface, `http.Serve`, `http.ListenAndServe`, the methods of a `http.Server` with these names, `httptest.NewServer` |
    | `net.DefaultResolver`, a field of a `net.Resolver` | the functions of `net` that dial, listen, look up or resolve, `net/smtp`, `net/textproto`, `net/rpc`, `log/syslog`, `crypto/tls`, `database/sql`, `http.ListenAndServe`, and what uses `http.DefaultClient` |

    A call of a method of an interface counts too, if a type in the table can have it: `d.Do(r)` for a `d` of the type `interface{ Do(*http.Request) (*http.Response, error) }`.
    go2lean does not see which entry the function uses.
  - *Once.* A `sync.Once` is a flag in the model.
    `once.Do(f)` runs `f` the first time and sets the flag after it (an in-out call, as for a `strings.Builder`), so it needs a variable or a field of a struct (also through a pointer to the struct: `c.once.Do(f)`), not a `*sync.Once`.
    `Do` also waits for another goroutine that runs its function in the same `Do`, and then sees what that goroutine wrote, as after a `Lock`.
    So `c.once.Do(f)` with a `c` that another goroutine can reach makes the struct that holds the `sync.Once` unknown, and the `//lean:heap` nodes that it reaches (issue #1937), and the function that calls it reads an input.
    A `sync.Once` in a local variable or in a local struct changes nothing else.
    `defer once.Do(f)` is an error (issue #1952).
    When `f` panics, Go sets the flag, and the model does not (a function that recovers cannot use `sync`).
    `f` is a function value and has its rules (see "Function values"): it uses the variables around it by value, so a function literal that changes one is an error.

## Strings.Builder and bytes.Buffer

These models are in `lean/Go2Lean/State.lean`.
A `strings.Builder` and a `bytes.Buffer` hold the bytes written so far.
A method that writes them gives the new value after its results, as a function that writes a slice parameter does, and the caller takes it back:
`b.WriteString(s)` is `let r ← Std.builderWriteString b s; b := r.2.2`.
So these calls are in-out calls, and the rules of "Shared memory" and "Pointers" apply.

- **`Grow` and `UnreadByte`/`UnreadRune` (issue #482).**
  The model of `bytes.Buffer` has no capacity, but in Go whether `Grow` moves the unread bytes (and so whether `UnreadByte` or `UnreadRune` just after it puts a byte back) depends on it, and two buffers with the same bytes and different capacities are one value in the model.
  So `b.Grow(n)` of a `bytes.Buffer` is an input (issue #138): it translates to `Std.bufferGrowIO` (`Std.bufferGrowIOP` for a `*bytes.Buffer`), takes a fresh tick of the world, and the function that calls it, and its callers, run in `GoIO`.
  The decision to move the bytes is an opaque function of the tick, so a proof cannot equate the `Grow` of two buffers, or of one buffer at two times, and cannot prove what `UnreadByte` does after a `Grow`.
  A call in a function literal, an `init` function or a package-level variable is an error (an input there is not supported, as for the clock), where it used to be accepted when the program had no `UnreadByte`.
  A program that calls both `Grow` and `UnreadByte` or `UnreadRune` is accepted (the whole-program check of #487 is gone); a `*bytes.Buffer` passed as an interface (`Grow(n int)` or `UnreadByte() error`) is not dispatched by the translator: the interface has no implementation among the types of the package, so the Lean term does not typecheck (a separate gap, not a false proof).
  `strings.Builder.Grow` has no read history and stays a pure model.
- **Forms.** `var b strings.Builder`, `b := &bytes.Buffer{}`, `new(bytes.Buffer)`, `bytes.NewBufferString(s)`, a `*strings.Builder` or `*bytes.Buffer` parameter (a function that writes it returns it, as for any pointer), and a field of a struct (`s.buf.WriteString(x)`, also behind a pointer).
  The address of a variable or a field (`add(&b, s)`, `add(&d.out, s)`) can go to a function that only calls `Write`, `WriteString`, `WriteByte`, `WriteRune`, `Len`, `Reset`, `Truncate` or `Grow` on it, or gives it to another such function: these methods keep no pointer to the buffer.
  A call that writes must be a statement, or the value of an assignment (`n, err := b.WriteString(s)`, `_, _ = …`): not a part of an expression.
- **Results.** The error of each write method is always nil in Go, and `n` is the number of bytes. The model panics when the length gets to 2^63 (as `append` does), so each spec has the bound as a precondition. `Grow(n)` panics for a negative `n` and for 1 TiB or more (Go panics or runs out of memory).
- **Output to a buffer.** `fmt.Fprint(&b, …)`, `Fprintln` and `Fprintf` with a `*strings.Builder` or `*bytes.Buffer` (or `&b` of a variable) write the text of `fmt.Sprintf` (`sprintfText format args`), so a proof knows the old bytes and that the new bytes come after them, and the new bytes where the model knows the text.
  The arguments have the rules of `fmt.Sprintf`: a basic type, an `error` with a verb that prints its text, or `nil`.
  A named type, a struct, a slice, a pointer or `args...` is an error, because the model would give one text for all its values (issue #790); print the fields, or `c.String()`, or convert the value to its basic type.
  Their results are the count and a nil error.
  A buffer or builder in any other place where an `io.Writer` is wanted (an argument of `io.Copy`, or of a function with an `io.Writer` parameter) is an error: the effect on the buffer would be lost.
- **Bytes().** The slice shares memory with the buffer in Go. The model gives a copy, so the rules of a slice expression apply: `b.Bytes()` is an error in a function that writes a slice (a write of a buffer counts), and as a return of the function, unless `b` is a local variable that holds a new buffer (`var b bytes.Buffer`, `b := &bytes.Buffer{}`) and the call is the value of the `return`.
- **Copies.** A copy of a `strings.Builder` or `bytes.Buffer` value (`c := b`, a call `f(b)`, a return of `b`) is an error: Go panics at the next write of a copied builder, and a copied buffer shares its bytes. Use a pointer.
- **Contracts.** `b.Len()` and `b.String()` can be used in a contract (a nil pointer reads as an empty buffer: guard it with `b != nil`). The loop invariants of a function that builds a string say the length so far.

## Readers

The read models are in `lean/Go2Lean/State.lean`. A `bytes.Buffer` holds its unread bytes, so a read takes bytes from the front, and `Len`, `Bytes` and `String` give the unread part, as in Go. A method that reads gives the new buffer after its results, as the methods that write do (the rules of "Shared memory" and "Pointers" apply), and `Read(p)` gives the new `p` last.

- **Buffer.** `Read(p)` (the count is the smaller of `len(p)` and `Len()`; an empty buffer gives `io.EOF`, unless `p` is empty), `ReadByte`, `ReadRune` (the size of the rune is 1 to 4), `ReadBytes(delim)` and `ReadString(delim)` (up to the first `delim`, or all the bytes with `io.EOF`), `Next(n)` (it panics for a negative `n`; the result has the rules of `Bytes()`), `Truncate(n)` (it panics if `n` is not from 0 to `Len()`), and `WriteTo(w)`.
  With unread bytes, `WriteTo` calls `w.Write` once.
  On return the buffer drops the bytes written and gives the writer's error, `io.ErrShortWrite` for a short write without an error, or nil and an empty buffer.
  `bytes.NewBuffer(buf)` takes the memory of `buf`, so its argument must be a new slice (`[]byte(s)`, `make`, `nil`, a literal or the result of a call): a slice that has a name is an error.
  `UnreadByte` and `UnreadRune` are exact: the model keeps the bytes read since the buffer was last reset and Go's `lastRead`, so they put back the same bytes and give the same errors as Go (a failed `UnreadRune` changes nothing, as in Go).
  The one thing the model does not know is whether `Grow` on a buffer that is not empty moves the unread bytes (it depends on the capacity); after such a move Go's unread puts back no byte, so an unread just after a `Grow` puts back an `opaque` choice of the bytes or none.
  `ReadFrom` and `Cap` have no model.
- **strings.Reader and bytes.Reader.** `strings.NewReader(s)` and `bytes.NewReader(b)` (the same rule for `b`) give a pointer to a `StrReader` (the unread bytes and the size).
  `Read(p)`, `ReadByte` and `ReadRune` give the new reader, `Len()` is the unread count and `Size()` the size of the whole text.
  A read at the end gives `io.EOF`, also for an empty `p`.
  `UnreadByte`, `UnreadRune` and `Seek(offset, whence)` are exact: the model keeps the bytes before the position, the position past the end that a `Seek` can give, and the position of the last `ReadRune`, so they move as in Go and give the same errors ("at beginning of string" or "slice", "previous operation was not ReadRune", "invalid whence", "negative position"); a failed unread changes nothing.
  `ReadAt(p, off)` reads from the whole text and does not change the reader (a negative `off` is an error, and a read of fewer than `len(p)` bytes gives `io.EOF`).
  `WriteTo(w)` calls `io.WriteString` for a `strings.Reader` and `w.Write` for a `bytes.Reader` when there are unread bytes.
  It advances by the returned count. `Reset(s)` makes a new reader of the same kind; the slice of `bytes.Reader.Reset` must be new, as for `bytes.NewReader`.
- **io.ReadAll and io.Copy.** `io.ReadAll(&b)` and `io.ReadAll(r)` of a `*bytes.Buffer`, `*strings.Reader` or `*bytes.Reader` give the unread bytes and empty it (an in-out call).
  `io.ReadAll(strings.NewReader(s))` of a new reader gives the bytes of `s`.
  `io.Copy(w, &b)` of a buffer is `b.WriteTo(w)`, and `io.Copy(w, r)` of a `*strings.Reader` or a `*bytes.Reader` is `r.WriteTo(w)`, as in Go.
  Both `WriteTo` and `io.Copy` can panic when the writer is nil or its method panics (#1158).
  Use `//lean:may_panic` unless you can prove there are no unread bytes.
  In that case the call returns `(0, nil)` without touching the writer or consuming an input tick.
- **io.Reader.** *A reader that the program supplies can panic* (issue #593).
  `r.Read(p)`, `io.ReadFull(r, p)` and `io.ReadAll(r)` of an `io.Reader` that is a parameter, a variable, a field or the result of a call, also with the results dropped (`r.Read(p)` as a statement, `_, _ = ...`), go through `Std.readerReadResult`, `Std.readerReadFullResult` and `Std.ioReadAllResult` (issue #595): the call can panic or exit, so a function that calls one needs `//lean:may_panic` for its contract to hold, as for `io.Copy` to a writer.
  `io.ReadFull` of an empty slice does not call `Read` in Go, and the model returns `(0, nil)` with no input.
  A new `strings.NewReader(s)` or `bytes.NewReader(b)`, an `*os.File` (`os.Stdin`) and `crypto/rand.Reader` keep their exact models, which cannot panic.
  Of the rest: an `io.Reader` stays opaque: the model does not know the bytes of a read, and the reader keeps no state.
  So a concrete reader becomes an `io.Reader` only if nothing else can see it afterwards: a new reader (`Total(strings.NewReader(s))`) is permitted, and a buffer or a reader that has a name is an error (a read through the interface would change it, and the model cannot give the change back).
  Read it with its own methods, or pass it to `io.ReadAll` or `io.Copy`.
- **Nil.** A method of a nil `*bytes.Buffer` or `*strings.Reader` panics. Guard a pointer parameter with `b != nil` in the contract.
- **Contracts.** `b.Len()` of a buffer and `r.Len()` of a reader can be used in a contract and in `//lean:decreases`: it is the number of unread bytes, so a loop that reads one byte at a time terminates.
- **Not modelled.** Embedding a buffer in a struct and calling a promoted method.

## Atomics and sync.Map

These models are in `lean/Go2Lean/Sync.lean`.
With one goroutine an atomic operation is a plain operation, so `atomic.Int64` (and `Int32`, `Uint64`, `Uint32`, `Bool`) have the Lean type of their value, and a method that changes it gives the new value after its results, as a method of `strings.Builder` does (an in-out call).
A call that changes the value must be a statement or the value of an assignment, not a part of an expression.
`c.Load()` is a plain read, and a contract can use it.

- **Shared memory** (issue #70). An atomic or a `sync.Map` behind a pointer (a field of `*T`: `c.n.Add(1)` in a method of `*Counter`, `atomic.AddInt64(&p.x, 1)`) or in the array of a slice (`xs[i].Load()`) is memory that another goroutine can reach: a goroutine of the caller can hold the same pointer, and that is not a data race.
  So each operation on it, except a `Store` of an atomic, starts from a value of the world that the model does not know (`Std.syncShared` and `Std.syncMapShared`, an input as in "The world of the inputs"; for an atomic in a struct, the whole struct: see the next item), and the function runs in `GoIO`.
  A proof cannot equate two `Load`s through a pointer, nor a `Load` and the `Store` before it:
  `func (c *Counter) Get() int64 { return c.n.Load() }` has no contract about the count.
  An atomic in a local variable, or in a field or an array element of one, or of a value parameter, is not shared: no other goroutine can reach it (the translator rejects `go` statements and a function literal that changes a variable around it), so the sequential model is exact there (`examples/syncs`: `CountTo`, `Swap`, `CAS`).
- **The struct is new after an acquire** (issue #152).
  An atomic publishes memory: another goroutine can write `s.data` and then `s.ready.Store(true)`, and a `Load` that sees `true` sees the new `s.data`, with no data race.
  So a `Load`, an `Add`, a `Swap` or a `CompareAndSwap` (and `atomic.LoadInt64(&s.x)` and the other functions) of an atomic that is a field of a struct behind a pointer (`s.ready.Load()` in a method of `*S`, `s.in.ready.Load()`) or in the array of a slice (`xs[i].ready.Load()`) gives that struct a value of a new tick of the world (`Std.acquireSharedPtr`, `Std.acquireShared`), as a `Lock` does (see "Mutexes").
  The translator puts that before the statement of the operation, and the operation then reads and writes the atomic of the new value.
  The receiver `s` is in-out, and the function runs in `GoIO`.
  So in `a := s.data; if s.ready.Load() { return a == s.data }` a proof cannot equate the two reads.
  Two reads after one `Load` are equal, and a `Store` is a release (it makes no write of another goroutine visible), so `s.data = v; s.ready.Store(true); return s.data` gives `v` in a proof.
- **Where an acquire can be.** In Go the operation is done where it is in the statement, and a read of the struct in the same statement could be before it.
  So a statement with an acquire on such an atomic must not read the struct elsewhere:
  `s.data == 0 && s.ready.Load()` and `s.a.Load() + s.b.Load()` are errors (a comparison of the pointer with nil, `len` and `cap` are not reads: `s != nil && s.ready.Load()` is permitted).
  Put the operation in a statement of its own:
  `ok := s.ready.Load()`. The acquire can be a statement, the value of an assignment or a `var`, a returned value, the condition of an `if` or the tag of a `switch`; in the condition of a loop, in a `case`, or in the right side of `&&` or `||` on a struct that is not a variable (`x > 0 && s.in.ready.Load()`) it is an error.
  In a function literal it is an error, as each input is.
- **What an atomic publishes.** go2lean takes an atomic to publish the struct that holds it, with what its fields reach, as a mutex guards the struct that holds it: see `docs/trust.md`.
  An acquire on an atomic or a `sync.Map` that is not a field of such a struct (an element of a `[]atomic.Int32`, a `sync.Map` in a slice) can publish any memory: its value is new at each operation, and it is an error in a function with a parameter that can reach plain shared memory (a parameter that reaches only mutexes, atomics and `sync.Map`s does not count).
- **Forms.** A local variable (`var c atomic.Int64`), a field of a struct (`c.n.Add(1)`, also behind a pointer: see above), and the functions `atomic.AddInt64(&x, d)`, `LoadInt64`, `StoreInt64`, `SwapInt64`, `CompareAndSwapInt64` (also for `Int32`, `Uint32`, `Uint64`) with `&x` of a variable or a field as the first argument. `Add` wraps around as in Go.
- **Not modelled.** A `*atomic.Int64` (a pointer to an atomic), a pointer argument that is not `&x` (`atomic.AddInt64(p, 1)`), `atomic.Value`, `atomic.Pointer`, `atomic.Uintptr`, `And` and `Or`, and a package-level atomic variable (a package-level variable that changes is an error, see #61).
- **sync.Map.** A `sync.Map` is a map from a key to an `any`, and it is never nil:
  `var m sync.Map` works. `Load` gives the value and whether it was there; `Store`, `LoadOrStore`, `LoadAndDelete` and `Delete` give the new map after their results.
  The key must have a basic type that is not a float and not a named type (`string`, an integer type, `bool`): the model holds the dynamic type, so `m.Store(1, …)` and `m.Store(int64(1), …)` are two keys, as in Go.
  A key of type `any` or a named type, `Range`, `Swap`, `CompareAndSwap`, `CompareAndDelete`, `Clear`, a `*sync.Map` and a `sync.Map` in a struct or a named type are errors (the values are an `any`, and the sum type of `any` has a case for each struct of the package, so the Lean types would be mutually recursive; before, the Lean model did not build).
  The values are `any`, so a proof needs `v.(int)` to be safe: the spec of `Load` and `Store` shows what a key holds.

## Tables from a sync.Pool

```go
var tables sync.Pool

t, ok := tables.Get().(*[1024]byte)
if !ok {
	t = new([1024]byte)
}
clear(t[:])
defer tables.Put(t)
```

A `Get` is an input (`Std.poolGet`): it gives nil and `false`, or a table with contents that the model does not know.
So a proof cannot say that the table is clear, that `Get` finds one, or that two `Get`s agree.
A `Put` does nothing in the model. That is right only if nothing else uses the memory that a `Get` gives, so go2lean reads each use of the pool in the package, also in functions with no contract.
One use that it does not know makes each `Get` of the pool an error, which gives the line of that use.
The rules are in `internal/translate/pool.go`:

- **The pool** is a variable of the package that is not exported and has no value (no `New`), of type `sync.Pool` or an array of them with constant indexes.
- **Get** is `t, ok := pool.Get().(*[n]T)`, with `T` a number or a boolean. With one result it is an error, because it panics if the pool is empty. A function of the package with the one parameter `p *sync.Pool` can hold the `Get`, as in `t := table[[1024]byte](&tables)`, if it does nothing but return a table from `p` or a new one.
- **Put** is `pool.Put(t)` or `defer pool.Put(t)`. `t` is a local variable from a `Get` of the same pool, `new(T)` or `&T{}`, and it is not nil there: after a `Get`, write `if !ok { t = new(T) }` or `if t == nil { t = new(T) }` at once, or use `if t, ok := …; ok { … }`.
- **No other name.** The function only indexes `t`, ranges over it, compares it, and gives `t` or `t[a:b]` to functions that do not keep it and whose results hold no memory.
  In those functions, and in the ones that they give it to, no function literal and no `go` statement uses it.
  They give it only to the calls of the library that go2lean knows to keep nothing: those that only read (`bytes.Equal`, `crc32.ChecksumIEEE`), those that write numbers (`binary.LittleEndian.PutUint32`, `slices.Sort`), and `Read`, `ReadAt`, `Write` and `WriteAt`, `io.ReadFull` and `io.ReadAtLeast`, if no such method of the program keeps its argument.
  Any other call of the library is an error, such as `bytes.NewReader(b)`, `r.Reset(b)`, `log.New(bytes.NewBuffer(b), "", 0)` or a call of `log/slog`.
  For assembly, `//go:noescape` promises that.
  It calls no method of an element (`t[i].m()`), which could get `&t[i]`.
  After the `Put` nothing uses `t`, and no function literal and no other `defer` has it.
- **A `Get` is an acquire** (issue #1924): another goroutine can change shared memory and then `Put` a table, and the goroutine that gets the table sees the change, with no data race.
  So a `Get` is an error in a function with a parameter that can reach shared memory, and so is a call of a function with one, as for a `Lock` of a package-level mutex (see "Mutexes").
  The code above is accepted there, since it cannot see what the pool gave: the `if` that makes a new table with `new(T)` or `&T{}` comes just after the `Get`, `clear(t[:])` comes just after the `if`, and nothing else uses `ok`.
  `t := table[[1024]byte](&tables)` with `clear(t[:])` just after it is accepted too.
  Go permits a `Get` to take any pool for an empty one, so a program that needs such a `Get` to order a write of another goroutine before a read has a data race in the run where the `Get` gives nothing.
- **Not modelled.** A pool of slices, structs or other pointers, and a pool in a struct or in a local variable. Put the `Get` in a `//lean:trusted` function.

## Mutexes

A mutex has no state in code that is not `//lean:system` (`lean/Go2Lean/Sys.lean`): the model has one goroutine, so a `Lock` always gets the mutex. But another goroutine can hold the same pointer, take the mutex between an `Unlock` and the next `Lock`, and change the memory that the mutex guards; that is not a data race (issue #147).

- **The struct is new after a lock.** A `Lock` or an `RLock` of a mutex that is a field of a struct behind a pointer (`s.mu.Lock()` in a method of `*S`, `s.in.mu.Lock()`) or in the array of a slice (`xs[i].mu.Lock()`) gives that struct a value of a new tick of the world (`Std.lockSharedPtr` for a pointer, `Std.lockShared` for a struct in a slice or behind a field: an input, as in "The world of the inputs").
  The call writes the struct, so it is an in-out call of the root (the receiver `s` is in-out, as for a method that writes `s.x`), and the function runs in `GoIO`.
  So `s.mu.Lock(); a := s.x; s.mu.Unlock(); s.mu.Lock(); b := s.x` gives no proof of `a == b`, and a method that locks has no contract that relates the fields at the call (`lean_old(s.x)`) to the fields after the lock.
- **One critical section is exact.** The reads and writes after the lock are on that value, so two reads in one critical section are equal, and a read after a write gives the value written.
  A contract can relate the result to the fields at the return (`result == s.n` for a getter with `defer s.mu.Unlock()`): the caller sees them, because a later `Lock` makes the struct new again and a read with no lock in between is the same memory in a program with no data race.
  `Unlock`, `RUnlock` and `defer s.mu.Unlock()` do nothing.
- **What a mutex guards.** go2lean takes a mutex to guard the struct that holds it, and the memory that the fields of the struct reach (a pointer field, a slice, a map).
  If the struct can reach a `//lean:heap` node, all of the state is unknown after the lock (issue #1922), as after a method of a caller: see "Where the state is unknown".
  The contract then says nothing of the nodes from before the lock, and the function runs in the heap.
  The same holds for an acquire of an atomic in such a struct, and for a call of a function of another package that locks, if it gets a value that can reach a node (`lib.Box[*node]`).
  Memory that a mutex in a struct guards and that the struct does not hold (another pointer parameter) is not made new: see `docs/trust.md`.
  A mutex that is not a field of a struct that the function can write (a package-level mutex, a field of a package-level variable, a `*sync.Mutex` variable or field) guards memory that go2lean does not know.
  A package-level variable does not change in the subset, so such a lock is an error only in a function with a parameter that can reach shared memory (a pointer, a slice, a map, an interface; a mutex, an atomic, a `sync.Map`, a pointer or a slice of them, an `io.Writer`, an `io.Reader` and a `time.Time` do not count).
  The same holds for a call of a function that has such a lock, itself or in a function that it calls (issue #1556), also through an interface, a function value or a method that the library calls (`Less` in `sort.Sort(x)`).
  Put the mutex in the struct that it guards.
- **Local mutexes.** A mutex in a local variable, or in a field of one or of a value parameter, is not shared: no other goroutine can reach it, so the lock does nothing and the function stays in `GoM`.
- **Errors.** A deferred `Lock` of a shared mutex (`defer s.mu.Lock()`), and a lock of a shared mutex in a function literal (a function literal does not run in `GoIO`). A call of a method that locks is an in-out call: see "In-out calls in an expression" below for `if s.Get() > 0`.
- **In-out calls in an expression.** A call of `copy`, or of a function of the program that writes an argument, or locks a mutex of it, and has one result can be a part of a condition of an `if`, the tag of a `switch`, a `return`, the right side of an assignment, a `var` or an argument of a call (`if s.Pop() > 1`, `switch n.getPhase()`, `f(n.getPhase(), n.Kind)`).
  The model makes the call before the statement, so it is an error if Go does not always make it (see below for `&&` and `||`), if another call is before it in the statement (also in a target: `a[f(k)] = 1 + s.Pop()`), or if the statement also uses a variable that can have the memory that the call writes (`x + bump(&x)`: Go does not say which is first).
  The last rule does not count for a function that only locks a mutex: with no data race, a read of the statement gives the same value before the lock and after it.
  A `case`, a function literal and a recursive function are errors too.
  In a function that uses the heap or a variable of the package that changes (`return r.NewRoute().Name(s)`, #1566), so is a call that writes a place in a node or in such a variable (`1 + copy(n.S, xs)`), and a read of a field or a variable in a statement with a call that writes it (`n.N + r.inc(n)`).
  Give the result to a variable in a statement of its own.
- **Two or more calls in one statement (#1566).** `x, y := g.Add(a), g.Add(b)`, `a.next, b.next = mk(1), mk(2)` and `return s.Pop(), s.Pop()` translate: Go makes the calls from left to right, and go2lean rewrites the statement to one call for each.
  Each value must be a call of a function or a method, or a simple expression, and so must each argument: a constant, `&x`, or a local variable whose address nothing takes and that no function literal uses, with operators that cannot panic.
  Go does not say when it reads something else beside a call (`s.Push(), s.n`, `s.Push(), set(xs, s.n)`, `10/k`), so this is an error. Read it in a statement of its own.
- **In-out calls in a condition (#1566).** `for it.Next() { … }`, `for n < 5 && it.Next() { … }`, `if a || it.Next() { … } else { … }`, `return ok && it.Next()` and `ok = ok && it.Next()` translate.
  go2lean rewrites them to the statements that Go defines them by: `for { if !it.Next() { break }; … }`, and `c := ok; if c { c = it.Next() }; return c`.
  For `&&` and `||` with such a call this needs the whole condition of an `if` or a `for`, the only result of a `return`, or the only value of an assignment to a variable.
  The invariant of such a loop must hold where the condition is evaluated, and also after the last call, which ends the loop.
  The proof does not know after the loop that the last call gave false. Say what follows from it with `ended()` (see [contracts.md](contracts.md)): `//lean:invariant ended() ==> t.i == len(t.xs)` for `for t.Next() { n++ }`.

## Math/big

The model is in `lean/Go2Lean/BigInt.lean` (issues #614 and #615).
A `big.Int` is its integer value, and a `*big.Int` is a pointer with one owner (see "Pointers"), so the checks of pointers reject a second name for the same `big.Int`.
The calls that translate are `big.NewInt`, `new(big.Int)`, `&big.Int{}`, and the methods `Set`, `SetInt64`, `Abs`, `Add`, `Sub`, `Mul`, `Div`, `DivMod`, `Sign`, `Cmp`, `IsInt64`, `Int64` and `String`.
`x.String()` and `fmt.Sprintf` with a constant format of literal text (no other `%`) around one plain `%d` of a `*big.Int` (`fmt.Sprintf("%d B", x)`) have the text of Go (`Std.bigIntString`, `Std.bigIntFormatD`, with the literal text joined by `GoString.concat`); a nil `*big.Int` prints `<nil>` and is not dereferenced.
Other verbs (`%v`, `%s`), flags, widths, a second operand, `%%` and a `big.Int` value are errors, as every other function and method of `math/big` (`SetString`, `Text`, `Neg`, `Rat`, `Float`, …) that has no model.
`run-diff` compares all of these with Go in `internal/diff/testdata/bigintcalls`, with nil receivers and operands, `z.Add(z, z)`, `MinInt64`, `MaxInt64` and values beyond `int64`.

`Set`, `Abs`, `Mul`, `Div` and `DivMod` write their receiver, so a call is an in-out call of the receiver, as for a slice.
The model reads the operands before it writes, as Go does, so `z.Mul(z, y)`, `z.Mul(x, x)` and `n.DivMod(n, b, m)` are the same as in Go, and `n` can be a pointer parameter that the caller sees changed.
`Div` and `DivMod` are Euclidean (the modulus is not negative), as in Go, and divide by zero with a panic.
A `nil` receiver or operand panics with the nil dereference, in the same places as Go, with two exceptions that the model follows:
`z.Set(z)` and `x.Cmp(y)` do not dereference when both pointers are `nil`.
These are errors:

- the result of `Set`, `SetInt64`, `Abs`, `Add`, `Sub`, `Mul`, `Div` or `DivMod` of a receiver that is not new. In Go the method returns its receiver, so the result is a second name for the pointer. Use the call as a statement, or call it on a new value: `z := new(big.Int).Mul(x, y)`, `c := (&big.Int{}).Set(s)`, `big.NewInt(n).Div(x, y)`, also in a chain. A deferred call is an error too;
- a `big.Int` that is a value (`var z big.Int; z.Mul(x, y)`): the method takes its address, and a copy of a `big.Int` shares its digits with the original. Use a `*big.Int`;
- `DivMod` with a remainder that is not a variable, or that is the receiver or an operand. Go does not specify the result when they share memory, so the model has a separate remainder variable;
- a comparison of two `*big.Int` with `==` (no pointer identity), and the rest of the rules of pointers (a copy that another name can write, the same pointer two times in a call that writes both).

`x.Int64()` is exact when `x` fits in an `int64` (`x.IsInt64()`); outside the range Go documents the result as undefined, and the model gives the low 64 bits as the pinned toolchain does, so a proof must show the range first.
A `*big.Int` as a field of a struct or an element of a slice translates, but the struct has no `DecidableEq`.
A package-level `*big.Int` (go-humanize has several) needs the package variables that call a function in their value: see "Package-level variables that change".

## Reflect

The model is in `lean/Go2Lean/Reflect.lean` and `lean/Go2Lean/ReflectText.lean` (issues #618, #620 and #688; [the observations](reflect.md)).
A `reflect.Type` is `Option Go2Lean.Reflect.Ty` (`none` is the nil `Type`), a `reflect.Value` is `Go2Lean.Reflect.Value`, which has type metadata and copied scalar payloads for the supported observations, and a `reflect.Kind` is a `UInt64` with the numbers of Go.
`reflect.ValueOf(x)` and `reflect.TypeOf(x)` evaluate `x`, with its effects and panics, and take its type from the static type of `x`:
`bool`, the integer types (`byte` is `uint8`, `rune` is `int32`, `int` is not `int64`), `uintptr`, `float32`, `float64`, `string`, the unnamed pointers, slices, arrays and maps of them, and concrete pointers to package-scope non-generic named structs or interfaces of library packages.
An untyped constant has its default type.
Untyped `nil` gives the invalid `Value` and the nil `Type`.
A typed nil pointer, slice or map retains its type.
The model can omit evaluating a constant, a conversion `T(nil)` or the builtin `new(T)` when only the type is observed.
`Value.Type` of the invalid `Value`, a method of the nil `Type`, and `Elem`, `Key` or `Len` of a type that has none panic, as in Go.
`==`, `!=` and a `switch` on a `Type` compare the types, with another `Type` or `nil`.

`reflect.StructTag` is represented as a byte string.
Direct `tag.Lookup(key)` and `tag.Get(key)` calls skip leading ASCII spaces, scan each name and quoted value by byte, and unquote only the first matching literal using the `strconv.Unquote` model.
`Lookup` returns the decoded string and `true`, even when the string is empty.
A missing key, a scan error before a match or an invalid matched literal yields `("", false)`.
`Get` returns the string component. The results on malformed tags follow Go 1.24.11.
The model supports tag strings and their conversions.
Retrieving tags from struct fields requires separate support.

For a supported named type, `Elem` of its pointer yields a descriptor with the declared name, package import path and Go display text.
Closed `TypeOf` calls also recognize package-scope non-generic named structs and scalars and unnamed composites with those types or static interface components.
For example, `TypeOf(map[string]any{})` describes a map with the empty interface as its element type.
Closed operands include constants, untyped and typed nil, builtin `new(T)`, empty composite literals and their addresses.
Unexported immutable package variables may use these initializers, including direct `.Elem()` on a concrete pointer descriptor.

An immediate empty-interface conversion of a represented operand keeps
the operand's dynamic type. Private functions with metadata parameters
can be called directly inside the package. Taking such a function as a
value is rejected because its callers cannot be checked at that boundary.

Copied Boolean, signed and unsigned integer and string values support
`Value.Bool`, `Value.Int`, `Value.Uint` and `Value.String`.
Named package-scope scalars have nominal type identity even when their
payload has the same Lean representation as a predeclared type.

These are errors, with the reason:

- an operand whose dynamic type is not known: an interface (`any`, `error`) or a type parameter;
- a defined type outside these shapes, such as a bare struct passed to `ValueOf` or a pointer to a local or generic type. Channel, function, complex number and `unsafe.Pointer` operands are also unsupported;
- `==`, `!=` or a `switch` on a `reflect.Value`, or on a struct or an array with one in it (Go compares what the `Value`s hold);
- every other method of a `Value` (`Float`, `Elem`, `Interface`, `IsNil`, `IsZero`, `Set…`, `CanSet`, `Field`, …) and of a `Type` (`NumField`, `Field`, `Method`, `Size`, `Comparable`, `Implements`, …), and every other function of `reflect` (`DeepEqual`, `Zero`, `New`, `Indirect`, `PointerTo`, …);
- a `Type` or a `Value`, or a value with one in it, as a type argument of a generic function or type (the generic code could compare it with `==`), or as a value of an interface other than `reflect.Type` (`any`, an interface of the package);
- a `Type` or a `Value` as an argument of `fmt` (also a `Kind`, which `fmt` prints with its `String` method);
- a parameter or a receiver with a `reflect.Type` or a `reflect.Value` in it, of an exported function or of a method, an exported package-level variable with one, and a function in a result that takes or gives one: another package can give a `Type` or `Value` whose dynamic type is outside the represented subset.
  An unexported function can take them: in the package every `Type` and `Value` comes from a call above.

### Writing the value of the caller

A package with a function that gives a parameter of type `any` to `reflect.ValueOf`, and one that calls `SetString` of a `reflect.Value`, has another model of `reflect` (issue #1910, `internal/translate/reflecttree.go`, `lean/Go2Lean/ReflectTree.lean`):

```go
func Fill(spec any, text string) bool {
	v := reflect.ValueOf(spec)
	if v.Kind() != reflect.Ptr {
		return false
	}
	v = v.Elem()
	…
```

Both functions must have a contract, or be used by a function with one, if the package has contracts. Else go2lean leaves them out, and the package keeps the model that only reads.

The value of the caller is a tree in the state of the package: a type as data, and its value. A `reflect.Value` is a place in that tree, so two of them for one place see the same writes.
In the model the parameter `spec` is the `Value` that `reflect.ValueOf(spec)` gives, and the contract holds for each type and each value of it.
See `examples/reflectfill`, which has the proof.

The model has `reflect.ValueOf` of such a parameter, and of a `Value`: `IsValid`, `Kind`, `CanSet`, `CanAddr`, `Elem`, `NumField`, `Field` and `SetString`. Each other function and method of `reflect` is an error in such a package.
Where the model does not know what Go does, it stops with an error that no contract permits, also with `//lean:may_panic`: for the `Elem` of an interface, and for a `Value` from before a write of a pointer above it.

**The contract assumes that the value of the caller is a tree**: no two ways lead to the same memory. With one pointer in two fields, Go changes both places, and the model one. See [trust.md](trust.md).

It is an error if:

- the package has a variable that a function changes, an exported variable other than an `errors.New` value, a `//lean:heap` type, a `//lean:trusted` function or a concurrent program, or if another package of the program calls it: the tree must be all the memory there is;
- a function with a parameter of type `any` has a second one, or another parameter with a pointer, a slice, a map, a function or an interface in it;
- the type of the parameter is a named type or an alias of `any`, such as `type B = any`;
- a parameter of type `any` has a use other than as the argument of `reflect.ValueOf` or of a function of the package, or an `any` comes from elsewhere;
- a `reflect.Value` is in a struct, a slice or an interface, is compared, or is the zero `Value` of a `var`;
- the package has a function literal, a `defer` or a `go` statement in a function.

A `//lean:def` function can say what is in the tree: `v.fields` are the fields of a struct, `v.field k` is a field, `v.elem h.reflect` is what a pointer points to, and `v.at h.reflect` is the value of a place.
`go2lean run-diff` skips these functions. `spike/reflect` compares each operation of the library with Go.

## Net/url and regexp

These models are in `lean/Go2Lean/Url.lean` and `lean/Go2Lean/Regexp.lean`.
A `url.URL` is a Lean structure with the fields of Go (`Scheme`, `Opaque`, `User`, `Host`, `Path`, `RawPath`, `OmitHost`, `ForceQuery`, `RawQuery`, `Fragment`, `RawFragment`); `url.Parse` gives a `*url.URL` (a pointer with one owner) and an error.
A field can be read and written through the pointer.
`u.Redacted()` returns `""` for a nil URL and replaces a present password (even an empty one) with `xxxxx` in a copy before formatting.
`u.ResolveReference(ref)` and `u.JoinPath(elem...)` translate to `Std.urlResolveReference` and `Std.urlJoinPath` (issue #462); the result is a new URL, and a nil receiver or reference panics as in Go.
A proof of `JoinPath` must bound the escaped path of the receiver: the library has no lemma for a URL that `Parse` gives, so the proofs of the examples cover only `ResolveReference`.
The library includes helpers for query values.
Translator support for them is pending (#475), including handling of the slices in `map[string][]string`.
Marshal methods remain unsupported.

The versions of Go do not agree on some URLs (issue #903), and a proof does not know the result for these:
`Parse` of `http://::1/` and each other host with two colons and no brackets, of a host with `[` that is not `[`, an IPv6 address with no zone, `]` and an optional port (`http://[a]/`), and of `///x`; `String` with no host and a path that starts with `//`; `ResolveReference` of `..//y` where the `..` removes the first segment.
For an error of `Parse` on such a host, a proof also does not know what the error wraps.
The other inputs have the same result in Go 1.24 to 1.28, except the quoting of runes in error texts: the model has the tables of Unicode 17 (Go 1.27 and later), and Go 1.24 to 1.26 have those of Unicode 15 (see `docs/trust.md`).
`url.Parse`, `url.ParseQuery` and `URL.Query` are errors in a module whose code can change `GODEBUG` while it runs: a file that is not a test names `Clearenv`, or has a `Setenv` or `Unsetenv` whose key is `"GODEBUG"` or is not a string literal (a constant, a parameter, a function value).
Such a helper anywhere in the module (`func Set(k, v string) { os.Setenv(k, v) }`) is enough; write each key as a string literal, or move the helper to another module.

`re.SubexpNames()` gives one string per capture plus the whole match at slot zero.
The whole match and unnamed groups have empty names.
Go shares this slice with the regexp. Read it locally or return a copy.
The translator rejects returning the view or calling the method in a function that writes a slice.
`re.SubexpIndex(name)` gives the first group with that name, even if it did not participate in a match.
A missing or empty name gives -1. Only the empty name allows a nil receiver.

A `*regexp.Regexp` is the pattern and its syntax tree, a value with one owner.
The translator accepts literals, `.`, classes with ranges, `^` and `\d \D \w \W \s \S`, `^`, `$`, `\A`, `\z`, `\b`, `\B`, groups (`(…)`, `(?:…)`, `(?P<name>…)`, `(?<name>…)`), `|`, and `* + ? {n} {n,} {n,m}` with their lazy forms, the escapes of one character and the octal escapes (`\0`, `\12`, `\141`), and two groups with one name (`${name}` is the first of them that took part in the match, as in Go).
The limits of Go are errors in the model too: nested counts whose product is more than 1000 (`(a{10}){101}`) and a program of more than 3355443 instructions.
The model does not compile a pattern of more than 1000 bytes (Go limits the height of the tree to 1000, and the model does not compute that height; see `docs/trust.md`).
Hex escapes accept exactly two digits (`\x41`) or a nonempty braced sequence (`\x{1F600}`) up to U+10FFFF, including in class ranges.
The 14 POSIX ASCII classes (`[[:alpha:]]`, `[[:^digit:]]`, also inside a longer class such as `[a[:digit:]-]`) are accepted.
A constant pattern with other syntax (inline flags such as `(?i)`, `\p{L}`, `\Q…\E`) or of more than 1000 bytes is an error; for a dynamic pattern, the model may return a different compile error or accept different syntax when the Go versions differ (see `docs/trust.md`).
`re.FindIndex(b)` returns the start and exclusive end of the first match as byte offsets in a `[]byte`.
`re.FindSubmatchIndex(b)` adds one pair per capture group, with `-1, -1` for a group that did not participate.
`Find…` gives an empty slice, not a nil slice, when there is no match (the model has no nil slice: `m == nil` is an error, use `len(m) == 0`).
`Split(s, n)` gives no fields for zero, at most `n` fields for a positive limit and all fields for a negative limit.
`re.Match(b)` searches the same bytes as `re.MatchString(string(b))`, including invalid UTF-8.
`FindAllIndex` and `FindAllStringIndex` give a start and exclusive end byte offset for each successive match.
`FindAllSubmatchIndex` and `FindAllStringSubmatchIndex` append one pair per capture, using `-1, -1` for an unmatched group.
All four follow the same limit and empty-match rules as `FindAllString`.
`re.FindAllStringSubmatch(s, n)` returns one row per successive match, with the whole match followed by the groups in order.
Unmatched groups give empty strings. A zero limit gives no rows and a negative limit selects all matches.
`re.ReplaceAll(src, repl)` expands capture references like `ReplaceAllString`.
Unbraced names consume Unicode letters, decimal digits and underscores, so `$1é` names a group while `${1}é` appends é to group 1.
`re.ReplaceAllLiteral(src, repl)` inserts the replacement bytes verbatim, including `$1` and `${name}`.
For a zero limit the `FindAll` forms return an empty slice before using the receiver, including when it is nil.
The four submatch forms (`FindAllSubmatch`, `FindAllStringSubmatch` and their `Index` forms) need a receiver that is not nil: with a nil one and a zero limit they return before Go 1.27 and panic since then, so a proof knows neither.

**A package-level pattern.** `var re = regexp.MustCompile("…")` is a constant of the model (`Std.regexpConst`), and `re.ne_nil` says that it is not nil.
The Lean build checks that the model compiles the pattern.
A `*Regexp` is a pointer, and `Longest` changes the regexp behind it, also in code that the model leaves out.
So the variable must not be exported, and each use of it in the package must be a call or a method value of a method that only reads (not `Longest`, `UnmarshalText`, `SubexpNames` or `Copy`, whose copy shares the names), or a comparison with nil.
Another use, such as an argument (`f(re)`) or a copy of the pointer (`p := re`), makes the variable an error.
So do a pattern that is not a constant, one that Go does not compile (the program panics when it starts), and one with a syntax that the model does not know.

The byte forms `re.Find(b)`, `re.FindAll(b, n)`, `re.FindSubmatch(b)` and `re.FindAllSubmatch(b, n)` (issue #545) return views of `b` in Go, and the captures of one match overlap.
The model gives copies, so the translator takes them as results of bytes.TrimSpace does: it rejects a return of a view, a view stored in a struct, a slice or a map, a copy of the outer slice, `append` to a view, `cap`, a comparison with nil (Go gives nil for no match, the model an empty slice), and any call in a function that writes a slice (the write could reach `b`).
Convert a match with `string(m)` or read it with `len(m)`, `m[i]` and `range`.
`re.Longest()` sets a flag on the regexp that the pointer points to, so every other name of that pointer sees it.
The model returns the regexp with the flag set (`Std.regexpLongest`), and the statement assigns it to the variable.
The translator accepts it only for a local variable that holds the result of `regexp.Compile` or `regexp.MustCompile`, and whose every use is a method call, a comparison with nil, or such an assignment.
A parameter, a package variable, a field, a copy, an argument, a return, an address, a method value or a function literal that uses the variable is an error.
A nil receiver panics in Go and in the model.

The library parser also recognizes inline `i`, `m`, `s`, `U` flags, scoped changes and Unicode classes (`\p` and `\P`) using the Go 1.27.4 names and Unicode 17 tables.
Earlier toolchains may reject a name or assign a different character to a class.
The translator still rejects constant patterns that use inline flags, Unicode classes, `\Q…\E` and `\C` (#551, #552).
A dynamic pattern with them compiles in the model; use the same Go and Unicode versions.

## Floats

Go preserves every bit in a `Float64bits(Float64frombits(b))` or `Float32bits(Float32frombits(b))` round trip.
For a NaN the Lean model uses an opaque result for the bits, sign, or copied sign (#337).
The differential test reports a differing result as unknown.
The translator uses the `GoIO` models `mathFloat64bitsIO`, `mathFloat32bitsIO`, `mathSignbitIO` and `mathCopysignIO`: each call of `Float64bits`, `Float32bits`, `Signbit` or `Copysign` is an input with a new tick (#382), so a proof cannot equate two observations of NaNs.
The function that calls one runs in `GoIO`, and a function literal, an `init` function, a package-level variable, a function value and a contract expression cannot call one: the translator rejects them (#138).

The models are in `lean/Go2Lean/Float.lean`.
`float64` is the Lean `Float` and `float32` is `Float32`, so the compiled model computes with IEEE 754 numbers, as Go does, and `go2lean run-diff` compares float results bit for bit (all NaNs are the same).
Lean 4.37 can compute concrete float operations in the kernel.
It canonicalizes NaNs and loses their signs and payloads.
What a proof shows is that the function does not panic (a float operation never panics: `x / 0` is an infinity or NaN), and the values that are not floats (an `int`, a `bool` or a `string` that the function gives).

- **Operations.** `+ - * /` and `-x`; `==` and `!=` as Go has them (NaN is not equal to itself; `0 == -0`); `<`, `<=`, `>`, `>=`. A float constant is the float with the same bits (`Float.ofBits`), rounded to the type as Go does.
- **Conversions.** An integer to a float rounds to the nearest (`Int64.toFloat`, `UInt64.toFloat`), and a float to `float32` and back are exact in the model as in Go.
  A float to an integer type truncates toward zero, for each integer type (`floatToInt`, `floatToInt32`, `floatToInt16`, `floatToInt8`, `floatToUInt64`, `floatToUInt32`, `floatToUInt16`, `floatToUInt8`; a `float32` is converted to `float64` first, which is exact).
  For NaN, an infinity, or a value that the integer type cannot hold, Go gives a value that depends on the machine (the Go spec says so: `amd64` gives the least `int64` for `int64(f)`, `arm64` the nearest value of the type).
  The model does not know it: it is `floatOutInt64 f` and the others, `opaque` functions of the float, so no proof depends on it (issue #145).
  The compiled stand-ins give what the machine that runs the model gives (`System.Platform.target`): on `arm64` the nearest value of the type and 0 for NaN (`arm64Int64` and the others), and elsewhere what `amd64` gives (`amd64Int64` and the others).
  So `run-diff` compares them with Go on `amd64` and on `arm64`; on another machine a call that converts a value out of range can differ from Go.
  On a machine where Go fuses `x*y + z` (arm64, ppc64, s390x), a result can differ in the last bit from the model:
  Go does not fuse on `amd64`.
- **Library.** `math.Abs`, `Floor`, `Ceil`, `Sqrt`, `IsNaN`, `IsInf(f, sign)`, `Inf(sign)` and `NaN()` are the Lean `Float` functions.
  `strconv.FormatFloat(f, fmt, prec, bitSize)` gives `formatFloatText f fmt prec bitSize` (an `opaque` text, as for `fmt.Sprintf`) and panics if `bitSize` is not 32 or 64.
  `strconv.AppendFloat(dst, f, fmt, prec, bitSize)` checks the bit size first and panics unless it is 32 or 64.
  It appends the same opaque bytes to the destination under the slice sharing checks.
  A wrapper can assign the result back to its slice parameter when it passes the append function checks and returns the extended slice.
  If the destination length or precision exceeds 2^40, the entire outcome after the bit-size check is opaque.
  `strconv.ParseFloat(s, bitSize)` has an opaque numeric result.
  For one to twenty ASCII decimal digits at bit size 64 the error is nil.
  The value can still be rounded. For other inputs the error is opaque too.
  `run-diff` cannot compare the opaque result with Go.
  `math.Trunc`, `Round`, `Mod`, `Max` and `Min` are exact (the same value as Go, also for NaN, the infinities and `-0`; `Mod` is computed from the mantissas with integers).
  For non-NaNs, `math.Float64bits`, `Float64frombits`, `Float32bits`, `Float32frombits`, `Signbit` and `Copysign` use the IEEE 754 bit pattern.
  The NaN limits above apply even to a round trip from bits.
  `math.Frexp`, `Ldexp`, `Modf`, `Nextafter`, `Dim`, `Logb` and `Ilogb` are exact too (ports of the Go code with the bit patterns, so also for the infinities, `-0`, subnormals, and an `Ldexp` exponent near the limits of `int`, where Go's `int` arithmetic wraps), and `run-diff` compares them with Go.
  `math.Pow`, `Exp`, `Log`, `Log2`, `Log10`, `Sin`, `Cos`, `Cbrt`, `Hypot`, `Tan`, `Asin`, `Acos`, `Atan`, `Atan2`, `Sinh`, `Cosh`, `Tanh`, `Exp2`, `Expm1`, `Log1p`, `Erf`, `Erfc` and `Gamma` are `opaque` functions of their arguments (`powValue x y` and the like):
  Go computes them in its own code, and the result can differ from the C library in the last bit, so the model claims no value and `run-diff` does not compare them.
  The other `math` functions (`Remainder`, `FMA`, `Lgamma`, `Nextafter32`, the Bessel functions, …) have no model.
  The constants of `math` are constants of Go, so they need no model.
- **Contracts.** A float cannot be used in a contract (an error that says so): Lean's `=` on a `Float` is not the `==` of Go, and a proof knows no value. State what a function does with `math.IsNaN` and the like in the code, and write contracts about its other results.
- **Errors.** A struct, an array or a type argument with a float is not comparable with `==` in the model (an error: Lean has no `DecidableEq` for `Float`, and `NaN != NaN` in Go); a map with float keys, `min` and `max` of floats, `%` (Go has no `%` on floats), the sorts and the order functions of `slices`, `cmp` and `sort` on floats, and a conversion to `uint64` are errors.
- **fmt.** A float argument of `fmt.Sprintf` and the like is `fmtArg "float64" x` (its text is the bits of `x`, so two different floats are two different arguments).

## Time

The models are in `lean/Go2Lean/Time.lean` (and `Sys.lean`).
A `time.Duration` is `Int64` (an `abbrev`), so the constants (`time.Second`, `30 * time.Second`, `time.Duration(n) * time.Millisecond`), the arithmetic and the comparisons are those of `int64`, with wrap-around as in Go.
`d.Seconds()`, `d.Minutes()` and `d.Hours()` do the same float operations as the Go source, so `run-diff` agrees bit for bit.
`d.String()` gives the same text as Go, including the sign, units and fractional digits.

A `time.Time` is an instant in nanoseconds since the Unix epoch (`Time.ns`); the zero `Time` is January 1, year 1.
`Add`, `Sub`, `Before`, `After`, `Equal`, `IsZero`, `Unix`, `UnixMilli`, `UnixMicro` and `UnixNano` are exact:
`Sub` stays at the limits of `Duration`, as in Go.
The model has no location and no monotonic clock reading, and `==` on a `time.Time` (or on a struct with one) is an error, because Go compares the location and the clock reading too: use `Equal`.
The calendar is the proleptic Gregorian calendar, in UTC:
`Year`, `Month`, `Day`, `Hour`, `Minute`, `Second`, `Nanosecond`, `Weekday`, `YearDay`, `Date` and `Clock` are exact, and the proofs know the ranges (`1 <= Month() <= 12`, `1 <= Day() <= 31`, `0 <= Hour() < 24`, and so on).
`time.Date(y, m, d, h, min, s, ns, loc)` and `AddDate` put a field that is out of range into the next, as Go does.
`Truncate(d)` and `Round(d)` count from the zero time, as Go does; `d.Round(m)` is as Go (it stays at the limit of `Duration`).
`Format(layout)` is Go's scan of the layout (`nextStdChunk` and `appendFormat`) for a time in UTC, with all the elements of a layout (`2006`, `Jan`, `Monday`, `15`, `PM`, `.000`, `.999`, `Z07:00`, `-0700`, `MST` and the others), so the common layouts (`time.RFC3339`, `time.DateTime` and so on) give the text that Go gives.
`m.String()` and `wd.String()` of a `time.Month` and a `time.Weekday` give the names.
- **Debug text.** Use `t.UTC().String()`. The call to `UTC` sets the zone and clears the monotonic clock reading before Go formats the text.
- **Zones.** The model has no time zones: `time.UTC` and `time.Local` are both UTC, `t.UTC()`, `t.Local()` and `t.In(loc)` give `t`, and `time.Date(…, loc)` does not use `loc`.
  You must check that each `time.Time` and each `*time.Location` that a function gets is in UTC, also a parameter, a field and the result of a `//lean:trusted` function: go2lean assumes it and does not check it (issue #1313).
  With another zone, a contract about the fields or the text of a time can be proved and be false in Go: `result == true` for `return t.In(loc).Hour() == t.UTC().Hour()` with a `loc` of Europe/Paris, or for `return t.Hour() == t.UTC().Hour()` with a `t` in that zone.
  Call `.UTC()` before you read a field of a time that can have another zone, and give `time.Date` only `time.UTC`: with another `loc` its instant is another one too. A program that runs with another `TZ` and uses `time.Local`, or a time from `time.Now()`, gives a different text in Go (see docs/trust.md). `time.LoadLocation`, `time.FixedZone`, `t.Location()` and `t.Zone()` have no model.
- **Parse.** `time.Parse(layout, value)` and `time.ParseDuration(s)` give `opaque` values and errors of their arguments (`parseTimeValue`, `parseTimeError`, `parseDurationValue`, `parseDurationError`). A proof knows that the same text gives the same result, and nothing else, so `run-diff` cannot compare them.

- **Unix units.** `time.UnixMilli` and `time.UnixMicro` accept all `int64` counts. The methods `t.UnixMilli()` and `t.UnixMicro()` round down, also for times before the epoch. The model wraps results that exceed the `int64` range, for which Go leaves the result undefined.
- **Range.** A proof of `time.Unix(sec, nsec)` requires a normalized instant less than 2^62 seconds from the epoch. This bound does not clip arithmetic results. `Add`, `Round` and `Truncate` use Go’s signed internal seconds since year one. `Date` and `AddDate` return an opaque instant if a calendar field exceeds 10^12 in magnitude or the normalized date falls outside the supported range.
- **The clock.** `time.Now()` gives a value that the model does not know: the spec of `Std.timeNow` says nothing of it, and each call has a new tick of the world (see "The world of the inputs"), so a proof cannot tell two calls apart or relate them (for example, it cannot show that `time.Since(start)` is not negative, or that two calls give the same time).
  `time.Since` and `time.Until` are the same, and `time.Sleep` does nothing.
  A function that measures time is verified for what it does with the values.

## Init functions

The package-level variables that are constants in the model (no function changes them) are in the order that Go initialises them: a variable after the ones that its value uses (`var derived = base + 1; var base = 10` gives `base` first), and the others in the order of the source (issue #344). The order is `types.Info.InitOrder` of the Go type checker.

An `init` function can fill package-level variables, as a lookup table that a loop fills from a slice (issue #69):

```go
var kindOrder = map[string]int{}

func init() {
	kinds := []string{"Namespace", "Service", "Deployment"}
	for i, k := range kinds {
		kindOrder[k] = i - len(kinds)
	}
}

func Less(a, b string) bool { return kindOrder[a] < kindOrder[b] }
```

A variable that an `init` function writes, and that no other function writes, does not change after the `init` functions: it is a table.
(A variable that another function writes too is a variable that changes: see the next section.)
Its value in the model is the result of the `init` functions, as Go runs them: each variable first gets its initial value (or the zero value), then each `init` function runs, in the order of the source.
Each `init` function is a Lean function (`init_1`, `init_2`, …) that takes the variables that the `init` functions write and gives their new values.
`initVars` runs them in order, and each variable is a definition, `def kindOrder := (GoM.valueD initVars (GoM.initFailed "<pkg>")).1`.
A function that reads the table reads this definition, as it reads a lookup table.

The body of an `init` function is translated as the body of a function: loops (`range`, and `for` with `//lean:decreases`), conditions, map writes, `delete`, `append`, `return`, `panic` and the library models are permitted.
A proof can compute the value of a table that an `init` function fills with no loop (`decide`, `rfl`).
The value of a table that a loop fills is in the model, and the differential test compares it with Go, but the kernel cannot compute a loop, so a proof needs the invariants of the loop.

If an `init` function panics or exits, or does not end, Go stops before any function of the package runs.
No run of a function of the package then sees the tables.
The model of an `init` function can also fail where Go returns, as at a slice expression past the length and within the capacity, or at `time.Unix` out of the range of the model.
So if the model fails, the variables that the `init` functions write have values that a proof does not know: a proof about a function that reads a table holds for each run of Go.

These are errors:

- an `init` function that uses a function or a method of the package (a call, or a function as a value). Its definition comes after the tables, and it can read a table before the `init` functions end;
- a variable that an `init` function writes, with a call in its initial value, and a variable whose initial value reads a variable that an `init` function writes (Go gives the initial value before the `init` functions run);
- an `init` function, or an initial value of a variable, that is left out of the model since nothing with a contract uses it, if the code that it runs can write a variable that a function with a contract uses (issue #1321):
  `func init() { helper() }`, where `helper` uses a channel and writes `N`.
  Go runs it first, so the model would have the wrong value.
  If nothing with a contract uses the variable, go2lean leaves the variable out too.
- a copy that shares memory with another variable, as in any function: `view = table` or `part = base[:2]` before a write through it, or two tables that share one map.

A package with contracts translates an `init` function if it uses a declaration that the contracts reach. An `init` function that uses nothing that the contracts reach, and that is not translated, is left out, with the variables that it uses.

## Package-level variables that change

A package-level variable that a function of the package writes is a field of the state of the package, `Mem` (issue #134). `Mem` also has the world of the inputs and the stores of the `//lean:heap` types (see "The heap" below), so a package has one state and one monad:

```go
var calls int

var doubles = map[int]int{}

//lean:requires calls < 1000000
//lean:ensures calls == old(calls)+1 && result == calls
func Next() int {
	calls++
	return calls
}
```

```lean
structure Mem where
  world : World := {}
  calls : Int64 := (GoM.valueD initVars (0, default)).1
  doubles : (GoMap Int64 Int64) := (GoM.valueD initVars (0, default)).2

def Next : (HeapM Mem) Int64 := do
  let v := ((← get).calls) + 1
  modify fun mem => { mem with calls := v }
  return (← get).calls
```

- **Which functions change.** A function that reads or writes such a variable, or calls a function that does, runs in `HeapM Mem`, as a function of the heap. The other functions do not change: a variable that no function writes is still a Lean definition, and a function that reads only such variables stays in `GoM`.
- **The initial value.** The value of a field at the start is the value of the variable after its declared value and the `init` functions, as Go gives it (`initVars`, see "Init functions").
  So `{}` is the state of the package before the first call, and an `init` function can fill a table that a function changes later.
  The declared value can have `make`, `len`, `cap`, `min`, `max` and conversions, but no other call, and it cannot read another variable that changes.
- **Contracts.** A contract of a function in `HeapM` can read a variable (`calls`, `doubles[n]`, `len(doubles)`, `doubles != nil`), and `old(calls)` is its value at the call; a loop invariant can read it too, and `old(…)` there is the value at the start of the function. A contract that reads a variable that changes, of a function in `GoM`, is an error.
- **The default frame.** The postcondition says that each variable that the function does not write (itself or in a function that it calls) has the same value, as for the stores of the heap (`h.calls = h0.calls`), and a loop says the same for the variables that its body does not write. The proof proves the frame.
- **Nodes.** A variable can hold the address of a `//lean:heap` node (`var top *Node`): a function can push a node and read it from the variable. A new node in the declared value (`var top = &Node{}`) is an error.
- **Pointer inputs for `run-diff` and `refute` (issue #327).** A function with a pointer to a marked type as a parameter (or a receiver) reads and writes nodes that its caller made, so the tools make a heap before the call, and Go and the model get the same one:

- `run-diff` makes, for each call, nil pointers, two arguments that are one node (an alias), and new nodes whose pointer fields are nil, new nodes, or a node that another field points to (a shared tail or subtree).
  Go builds the nodes with `&T{…}`; the model builds them with `Heap.new` from the state of the call.
  After the call, both print the result and then the nodes that the pointer arguments and results reach, numbered in the order of a walk (`Node#0{1 a Node#1{3 b nil}}` for a list of two nodes with the values 1 and 3 and the tags `a` and `b`, and `Node#0` again for a node seen twice).
  A write that the model loses, an alias that it breaks, or a node that it copies shows as a difference.
  A function that returns a pointer has the nodes of the result printed too.
- `refute` takes the nodes from the arguments:
  `nil`, `&T{…}` (a new node; its pointer fields can be `&T{…}` or `nil`), or the name of a node that `-cell name=&T{…}` made, as in `-cell 'c=&Counter{N: 5}' ./pkg.Add2 c c`.
  The theorem is about the state with these nodes (`go2leanRefuteMem`, a closed term in the file of `-keep`) and uses `HeapM.not_triple_state`, so the precondition and the postcondition can read the heap at the call and after it.
  A function whose contract reads the heap, with no pointer argument, is refuted from the empty heap.
  A contract that calls a `//lean:def` function is not decided (the definition is a `Prop`).
- What a heap can be, so that no case is one that the model does not model: a node points only to nodes that exist before it, or to nil.
  So there is no cycle, no back pointer (the `prev` of a doubly linked list) and no node that points to itself in the input: the contracts about lists (`length(p)`, `reach`, a loop that walks a list) say that a chain ends in nil.
  A function can make a cycle itself, and its run is compared as any other.
  Each pointer is nil or the address of a node of the heap, so a pointer never has an address that is not in use.
  `refute` checks this for the nodes that it is given: a name must be declared before its use.
- A type that the test cannot make is rejected (`refute`) or skipped, with the reason (`run-diff`): a field that is a map of pointers, an array of pointers, a float, a named type, an interface or an embedded field, and a type that contains itself (`type T struct{ Kids []T }`, or two types that contain each other): the inputs have no bound on their depth (issue #831).
  A list node with a pointer to itself is not this case.
  A node has integers, booleans, strings, slices, arrays and maps of them, pointers to marked types, and owned slices of pointers to marked types (`Items []*Node`, #559): the elements are nil, a node that exists (so a node can be held twice by one slice, or be the `Next` of another node: identity and shared tails are kept) or a new node, all made before the node that holds the slice, so there is no cycle.
  Each slice is a new slice of its node (no other node or argument shares its memory, and it is never nil: an empty one is `[]*Node{}`), so a test of `r.Items == nil`, or of a write that two slices see, is not made.
  `refute` reads the same: `-cell n=&Node{}` and `&Reg{Items: []*Node{n, nil, n}}`.
  A pointer to a struct that is not a `//lean:heap` type (an owned pointer, `Option` in the model) is `nil` or `&T{...}` for `refute`, as a parameter or a field (issue #146); `run-diff` does not make these.
  `refute` writes a float argument as you typed it (`-1.5`), and `refute F -- -1` ends the flags at `--`.
  A struct with a `String` method is compared by its fields, as the model prints it.
  An `any` is compared by its dynamic type and the value in it: `example.com/m/a.Kind{int(1)}`.
  An exported struct or named type of another package of the module that the package imports, in a parameter, a result or a field, is made and printed as one of the package (issue #146), and a literal for `refute` can name the types of the packages that the file of the function imports, or else another file of the package (`Pair{A: shapes.Box{W: 2}}`, `shapes.Kind(3)`).
  So is an instance of a generic struct (`gen.Box[int]`), and a struct that holds one of a package that the package under test does not import itself.
  The exceptions are parameters that the Go test cannot write: a struct of another package with an unexported field, and a type of an `internal` package that the package under test cannot import.
  Another exception, also for a result, is an instance with a type argument that the Lean side has no type for, such as a pointer or a function (`gen.Tag[*T]`).
  `run-diff` skips a function with one, says why, and tests the others; `refute` gives the reason as an error.
- `refute` makes and builds the models of the packages that the package imports. `run-diff` does not: it uses the ones that `gen`, `check` or `refute` made and `lake build` built. After a change of an imported package, run `go2lean check` first, or `run-diff` compares the new Go code with the old model of that package.
- A bounded quantifier in a contract (`0 <= i && i < len(xs) && …`, or `… ==> …` for `forall`) is decidable by `refute` (issue #149).

**Proofs.** `go_verify_heap` is the default proof, as for the heap. See `examples/counters`: a counter, a cache in a package map, a table that `init` fills and a function changes, a stack of nodes, and a loop whose condition reads a variable, all proved by the default proof.
- **The differential test** runs the calls of the functions in a mixed order, one after the other from one state, as one Go process does; a panic ends the program in both (the next call starts from the state at the start).

The rules, so that the model is the same as Go:

- **The memory of a variable is its own.**
  A slice or a map in a variable is used only by an index (a read or a write of an element), `len`, `cap`, `delete`, a `range`, a comparison with `nil`, an append to itself, or as an argument of a standard library function that writes no argument and whose result holds no slice, map or pointer (`strings.Join(names, ",")`).
  A new value of it must be new memory: a literal, `make`, `nil`, an append to itself.
  So `c := cache`, `return cache`, `names[1:]`, `f(cache)` for a function of the package and `names = other` are errors: a copy would share the memory, and the model would copy it.
- **The types.** A variable that changes cannot hold a pointer to a type that is not `//lean:heap`, an interface other than `error`, a function, a channel, or a slice or a map in a slice or a map. A variable of a type of the standard library (a `sync.Mutex`, an atomic, a `strings.Builder`) keeps the rules of its type.
- **An `io.Reader` variable (issue #489).**
  `var rander = rand.Reader` that a function changes is a field of `Mem` of the type `Go2Lean.Reader`: a source with no identity, whose reads take a new tick of the world (see "The world of the inputs").
  It needs a declared value (a nil reader has no model).
  It can be the first argument of `io.ReadFull` and `io.ReadAll`, an `io.Reader` argument of a function of the package (a copy of the interface value), and the target of `rander = r` where `r` is `crypto/rand.Reader` or an `io.Reader` variable or parameter.
  A comparison (`rander == nil`), a method call (`rander.Read(p)`), a copy, an argument of another function and an assignment of a reader that the model has no value for (`strings.NewReader`) are errors: the model has no identity and no nil of readers, and a custom reader can have effects.
  A read of the variable is a read of an `io.Reader` that the program supplies (`SetRand(r)` can store a reader whose `Read` panics, #593), so a function that reads it can panic or end the program and must have `//lean:may_panic` (the opaque reader results of #595; the proof is by `go_verify_heap`, #627).
  Without it the default proof of the function fails (the check reports it).
- **Another package.** A direct sequential call of a function or a method of another package of the module can use that package’s variables and marked stores through `Heap.liftPackage` (#598, #1566): `s.l.Add(v)`, where `l` is a `*list.List` with `//lean:heap` nodes.
  The caller’s `Mem` has one slot for each reachable store or variable, even when multiple imports reach it, and one world for all calls.
  The arguments and results follow the rules of a call with no state: a slice, a map or a pointer that the function writes comes back, and two names for one memory are an error.
  Two copies of a struct with the same nodes are fine (`b := *a; b.SetFirst(7)`, and then `a.First()` is 7): the nodes are in the store of their package.
  The importer can have a node itself only if go2lean can copy it, see ["The nodes of another package"](#the-nodes-of-another-package) (issue #1785). If it cannot, put what the callers need in the contract of the method.
  The default frame of a function says nothing about the state of another package, and neither does the axiom of a `//lean:trusted` one. A loop that calls no function of another package keeps that state in its invariant.
  Direct access to imported variables, generic functions and methods, a method as a value, a call in a function literal, and deferred or concurrent heap calls are rejected.
  For packages that own or import this state, initialization cannot call functions or refer to imported state.
  This includes initialization behind a blank import.
- **The writes.** `&v`, a call that writes `v` through an argument (`fill(names)`, `sort.Strings(names)`), `clear(v)`, a `range` that assigns to `v`, and a `range` over `v` whose body writes `v` are errors.
- **The address of a place in a node.** `set(&p.n)` and `p.c.hit()` give the function a copy of the place, and the model writes it back after the call.
  So the call is an error if the function, or one that it calls, also reads or writes this field of a node of the type (`func b(x *int, q *P) int { *x = 9; return q.n }`), if it gets the address of the same field two times (`b(&p.n, &q.n)`), or if it uses or writes something that the path to the place reads (`&p.next.n` and `q.next`, `&a[g]` and `g`).
  A function that only reads the place gets a copy too: the call is an error if the function writes the field in another way (`func r(x *int, q *P) int { q.n = 40; return *x }`). go2lean compares types and fields, not nodes, so it also rejects two nodes that are different (issue #1086).
- **The order of evaluation.** Go does not fix the order of a read of a variable and a call in one expression (`count + bump()`, where `bump` changes `count`), and the model would fix one.
  So a statement that reads a variable and calls a function that changes it is an error: read the variable in a statement of its own.
  A read in the arguments of the call itself is fine (it comes first), and so is `v = f()` (the value comes first).
  The same rule holds for a field of a `//lean:heap` node and a function that writes this field, of any node of the type (`p.n + inc(p)`, issue #1031), except that the two sides of `&&` and `||` have an order, so `p.n > 0 && inc(p) > 2` is fine.
  A function writes a field also if it gives the address of the field to a call (`set(&p.n)`) or calls a method that writes it (`p.c.hit()`). go2lean compares types and fields only, so `len(p.a)` of an array and `p.n + fresh().n`, where `fresh` sets `n` of its own new node, are errors too.
- **Function literals and goroutines.** A variable that changes, in a function literal, is an error: the literal does not run in the state. In a `//lean:system` program it is an error too.
- **Other goroutines.** Another goroutine can change a package-level variable.
  A function that uses the variables that change and locks a mutex, uses an atomic, a `sync` type or a channel, or has a `go` statement, itself or in a function of the program that it calls, is an error: after such an operation a write of another goroutine can be visible.
  So the cache with a mutex (`mu.Lock(); cache[k] = v; mu.Unlock()`) is not translated yet.
  `docs/trust.md` has the assumption that the model makes for the other functions.

## Pointers

A pointer `*T` is a value with one owner in the model (`Option T`), like a box in Rust. A linked list or a tree is a nested value. A method with a pointer receiver, or a function that writes through a pointer parameter, returns the final value, and the caller takes it back.

The translator rejects the code where two pointers to the same value can both be used:

- a write to memory that has a second name, if the other name can be read after the write:
  `n := l.head; m := l.head.next; n.next.v = 7; return m.v`.
  A copy of a pointer is not an error by itself, also in a function that writes:
  `last := l.tail; l.n++; return last.v` is accepted, and so is a pointer that walks a list while the function writes other memory (issue #1569).
  A call that writes counts too, if the call or the code after it can read the other name,
- a pointer that goes into a field, an element or another place that lives on, while its first name lives on (see "Stores that share memory"), and a parameter that the caller gets back with two names for one node in it,
- in a `//lean:trusted` function, in a function literal, and in a package with a `//lean:system` function: each copy of a pointer in a function that writes through a pointer, other than a move, such as `l.head = &Node{Next: l.head}` or `l.head = l.head.Next`,
- a return of a pointer that is not new (new: `&T{…}`, `new(T)`, `nil`, a call result, or a local variable that holds only such values),
- two arguments of a call that can be the same memory, where the call writes one of them,
- the address of a variable (`&x`) that the function uses again, other than as the argument of a call that writes it (see "Places as arguments" in "Shared memory"), and a comparison of two pointers other than `&a[0] == &b[0]` (the model has no pointer identity).

A cycle cannot be built.

## The heap (`//lean:heap`)

**When to use it.** Mark the struct type if the value model rejects one of these: a map of pointers (`map[string]*Task`); a write through the pointer that is the value of a `range` loop (`for _, t := range tasks { t.phase = "done" }`); or a second name for a pointer that the function writes through (`n := g.nodes[name]; n.start()`).
For a marked type each of them translates as it is, and two names of one node see the same writes.
The value model has a copy for each name, so there it is an error.
A function literal or a goroutine that uses a marked type is an error for now (#90): for a run loop that starts a goroutine for each task, put the decision (which task may start, what the next phase is) in a function of its own, and mark the type for that.
A marked type cannot have a field that holds a slice or a map of slices or maps, or a struct with a slice or a map in it (a `Task types.Task` field, where `Task` has a slice): make it a pointer to a marked type, or give the node the fields that it needs.

A struct type with the comment `//lean:heap` lives in a heap, as in Go (issue #90, level 2 of `docs/design/shared-memory.md`). A `*T` of such a type is an address (`Option (Ref T)`), and two pointers can be the same node. So a doubly linked list, a cache that keeps its nodes in a map and in a list, and a cycle can be written:

```go
// Node is a node of a doubly linked list.
//
//lean:heap
type Node struct {
	Key, Val   int
	prev, next *Node
}
```

The model has one state for the package, `Mem`: the world of the inputs (see "Input, output, exit and mutexes") and a store for each marked type.
A function that uses the heap (it makes, reads or writes a node, or calls a function that does) runs in `HeapM Mem`.
A function of `GoIO` or `GoM` can be called from it.
A contract of such a function is a triple for each heap `h0` at the call:
`⦃ fun h => h = h0 ∧ P ⦄ F ⦃ fun r h => Q ∧ frame ⦄`.
`P` reads the heap `h` at the call, and `Q` reads the heap `h` after the call and, in `old(…)`, the heap `h0`.

The translator knows:

- `&T{…}` and `new(T)` (a new node), `p.f` (a read), `p.f = v`, `p.f.g = v`, `p.items[k] = v`, `p.n++` (a write), `p == q`, `p == nil` and `*p` of a node that has no slice, map or pointer,
- a read or a write through `nil` panics, as in Go,
- pointers as parameters, results, local variables, fields of other marked types, and values in slices, maps and structs that are not marked (an address is a plain value),
- methods with a pointer receiver,
- a slice or a map field of a node: an index, `len`, `delete`, a `range`, a comparison with `nil`, and an append to itself. A slice or a map that is written to a node must be new (`make`, a literal, `nil`, or an append to one of these),
- a part of a slice of a node, where nothing else gets its memory: the elements of an append (`append([]*T(nil), p.s[i:]...)`, `q.s = append(q.s, p.s...)`), `copy` from it and to it with no call in an operand (`copy(p.s[i+1:], p.s[i:])`), and a part of the slice for the node itself (`p.s = p.s[:k]`),
- `//lean:decreases length(p)` in a loop that steps `p = p.f`: the number of steps from `p` to `nil` (`Heap.length`),
- a function that calls itself, with a measure that can read the nodes (see "Recursion").

**Contracts over the heap.** A `//lean:requires`, a `//lean:ensures` and a loop invariant of a function that uses the heap can read nodes: `p.f`, `p.f.g`, `*p`, `p != nil`. In a postcondition, `old(p.f)` is the value at the call. A read through `nil` in a contract gives the default value of the type (`Heap.at!`), so a contract says `p != nil` where it needs it.

**A `range` over a slice or a map of a node (issue #1754).** Go reads each element from the node at its pass, and the model from a copy before the loop.
So the body of `for _, x := range p.s` must not write what the loop reads later. It is an error to write an element of the field `s` of a node, through `p` or another pointer, or to call a function that writes the field `s` of a node.
The body can write other fields, the element of the pass (`p.s[i] = v`), and a new slice or an append (`q.s = append(q.s, x)`).
It cannot give a node a part of its slice (`q.s = q.s[1:]`): an append to that would write the elements that the loop reads. A deferred call runs after the loop, so it can write them.
Else write after the loop, or use `for i := range p.s { x := p.s[i] … }`, which reads the element at its pass in the model too.

**The body of a trusted function** (issues #891, #892). The contract of a `//lean:trusted` function is an axiom, with the default frame (below) in it: what the function does not change is the same after the call. go2lean does not translate the body. It reads it, and the bodies of the functions of the program that the body can run, to find what they can change:

- **A slice, a map or a pointer parameter.** go2lean follows the parameter, and each local variable, struct, interface, error or address (`uintptr`) that takes a value from it.
  The parameter is the same after the call only if each use on these paths is one of these: an index, a slice expression, a `range`, `len`, a comparison, a call of a function of the program that only reads it, or a call of a function of the standard library that go2lean has a model for or that is in its list of functions that only read (`stdReads` in `internal/translate/trustedbody.go`: most of `bytes`, `slices`, `maps` and `sort` that do not write, the print functions of `fmt`, `log` and `log/slog`, `json.Marshal`, the bytes of `json.Unmarshal`, `bytes.NewReader`, the hashes, `os.WriteFile`).
  After each other use (an argument of a function literal, `panic`, an iterator over the memory such as `bytes.Lines`, a write through `reflect` or `unsafe`, `template.Execute`, a function of another module) the caller knows only what the contract says of the final value.
  This is also so for a `*regexp.Regexp`, a `*strings.Replacer` and a `*time.Location`: their methods only read them, except `Longest` and `UnmarshalText` of a `Regexp` (issue #1297).
  If the body does not write it, say so: `//lean:ensures len(xs) == old(len(xs))` and `//lean:ensures forall i :: 0 <= i && i < len(xs) ==> xs[i] == old(xs[i])`.
- **A result with the memory of a parameter** counts as a second name for it, so a later write of one name is an error if the other is read after it.
  Where the body, or a function of the package that it calls, has `unsafe.Pointer`, a channel, a function value (a literal, `m.Store` without a call, an iterator), `defer`, `go`, or a call of the library or through an interface that can put one argument in another (`m.Store(k, v)`), go2lean does not see which part of the parameter the result has: it takes any part of each parameter that can reach a result, and takes two results, or two parts of one, to share memory if their types can.
- **A method of an interface of another package** (issues #1713 and #1718).
  The interface can hold a value of any type, also one of the standard library that the other package gives.
  So a call of the method in the body can run each method of the program, and can write each `//lean:heap` node that it gets: the state is unknown after it, as for an interface of the standard library.
  A function of another package that calls a method of an interface, other than `Error`, is the same: that package does not see the value that this one puts in the interface.
  A call of `Error()` of an `error` can run each `Error`, `String`, `GoString` and `Format` of the program, as the error of the library can print a value in it (the `Addr` of a `*net.OpError`, issue #1721).
  The same holds for a method value (`f := x.Run`) of such an interface, and for one of a library type that holds an interface (`(&exec.Cmd{Stdout: w}).Run`).
- **A node of another package** (issue #1876).
  The state of that package is unknown after a body that has a value with such a node (`c.Node().V++`), that goes through one in an embedded field, or that gives the library, or code of another package that can give it to the library, a value that reaches one, also through a field that is not exported.
  A pointer to a struct with a node in it reaches the node, in the package of the node too: `json.Unmarshal(b, c)` can write `c.L.V` (issue #1895).
  The same holds for what a function of a third package does with such a node, and for a value in an interface, which can have a node of each package that this one imports.
- **A decoder and a node** (issue #1165):
  `json.Unmarshal(d, p)` for a `//lean:heap` node `p` runs the `UnmarshalJSON` or `UnmarshalText` method of the type of a field.
  It is an error if the method can keep its input or other memory in the field:
  `*x = b`. go2lean accepts one that copies (`*x = slices.Clone(b)`), and that has no value of another type of the program with a method and no interface other than an error.
  It does not read a method with a pointer receiver in another package, so that one is an error if the type can hold a slice or a map, also if it copies.
- **A slice expression** in a body that writes a slice follows the rules of a function that go2lean translates, except in `for _, t := range c.tok[k:end]`, if the elements hold no memory: no variable has the slice. `a = a[1:]` on a parameter is an error, because the contract would speak of another `a` than the caller has.
- **Memory after the length of a slice parameter** (issues #892 and #1516) is an error, also for a read: a longer slice of the caller has it, and the model of the function does not.
  So the body cannot append to the parameter, give it to a function that writes up to the capacity (`bytes.NewBuffer`, `Scanner.Buffer`), or slice it to a bound that is not visibly at most its length. go2lean sees that for `0`, `len(b)`, `len(b)-1`, `len(b)/2`, `min(n, len(b))`, the index of `range b`, and a variable that only has one of these. go2lean looks at the slice that is the parameter, and not at a slice inside one (`r.in[:4]`): it accepts no caller that puts a part of a longer slice there.
  In other cases, say it with `b[:n:len(b)]`:
  Go panics if `n` is more than the length, and an append to the result copies it when it needs more.
- **A parameter that the body keeps** (issue #911) is an error: the body can put a slice, a map or a pointer of the parameter in another parameter, in another part of the same one (`a[0] = a[1]`), or in a package-level variable, and that place has a type that can hold it. go2lean does not see each way to do this (below).
  The model would not know that the two share memory. go2lean follows the memory through the local variables, function literals, the functions of the program, channels, and the functions of the library that keep an argument (`container/*`, `reflect`, `sync.Pool`, `sync.Map`, `sync/atomic`, `maps.Copy`, `context.WithValue`); if it does not know where the memory goes, it takes the worst case.
  So a body that uses `reflect` or `unsafe` on a parameter can be an error although it keeps nothing.
  A load or a store of a number at an offset is not one, if the slice is a parameter, or a part of one, or is in a struct that the caller gave (`r.in`), and its elements hold no memory:
  `*(*uint64)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), i))` for a `b []byte`.
  For a slice of an array in a struct (`h.a[:]`), a slice whose type `unsafe` changed, or one in a variable that `:=` declares, it is an error: a number near it can be an address.
  Store a copy (`p.X = slices.Clone(s)`), or do the assignment in code that go2lean translates.
  A function with no body keeps each argument, unless it has a `//go:noescape` line and the argument is a slice of, or a pointer to, numbers and booleans.
  With a `//lean:same_pointers` line on the trusted function, the memory can also hold slices and pointers ([contracts.md](contracts.md)).
  So is a parameter that a method of the standard library can keep in its receiver, if the receiver has a place for it:
  `r.Reset(b)` of a `*bytes.Reader` parameter (issue #1350).
  A method whose name says that it copies (`Write`, `Read`, `Load`, `Append`, `Encode` and the like) keeps nothing.
  The library, or a function of another package of the program, can give the parameter to a method of the program: `io.ReadFull(r, b)` calls `r.Read(b)`, and `json.Unmarshal(b, v)` calls an `UnmarshalJSON`. go2lean does not follow which one. It counts what each method with such a name does with each argument, of each type of the package and of the packages that it imports: the names in `libraryHooks` (`internal/translate/trustederror.go`), those of the interfaces of the library that the program uses, and those that it calls itself. A method counts only for the packages of the library that can call it (`hookCallers`, issue #1692): `Scan` for `database/sql` and the scan functions of `fmt`, `UnmarshalJSON` for `encoding/json`. A name that is not in that table counts for each call, and `reflect`, the templates and `net/rpc` can call each method. A `Push` counts only if its first parameter is an interface, as in `container/heap`, and a `Set` only if it is a string, as in `flag`, unless the program uses such an interface. The documentation of the library says that a method must not keep the argument, so most programs have none.
- **A package-level variable that assembly writes** is an error if the model uses it: an instruction in an assembly file of the package that has `·name(SB)` as the operand that it writes, a use in a macro that go2lean does not know, and a `DATA` line, which gives the variable its first value.
  An instruction that reads it, or takes its address, as for a table, is accepted.
  You trust that the assembly writes nothing through that address.
- **Memory that assembly returns** (a slice, a pointer) is an error for a function with no body that has `//lean:trusted`: two results can be the same memory. A `//lean:trusted` Go function can call the assembly and return a copy.
- **Memory that the body reaches with `unsafe`** (issues #1325 and #1335) must be in the slice or the string, up to its length and not its capacity, or in the one value that the pointer points to.
  This counts each byte of a load or a store.
  `*(*byte)(unsafe.Add(unsafe.Pointer(unsafe.SliceData(b)), i)) = v` needs `0 <= i && i < len(b)`, and the same with a `uint64` needs `0 <= i && i+8 <= len(b)`.
  A pointer to a larger type counts too, with no computed address:
  `*(*uint32)(unsafe.Pointer(&b[0])) = v` needs `4 <= len(b)`. go2lean does not check it, so say it in a `//lean:requires` line.
  A write past the length changes a longer slice of the caller, and the model does not have that write.
- **A write after the return** (issue #906) is an error: a `go` statement, or a function that go2lean knows the library calls later (`time.AfterFunc`, `context.AfterFunc`, `http.HandleFunc`, `runtime.SetFinalizer`, a flag variable), that writes a parameter, the state or the memory of a result. go2lean accepts a goroutine that writes only if it sees that the body waits for it, in one of these forms: a local `var w sync.WaitGroup` with `w.Add(1)` just before `go func() { defer w.Done(); … }()` (or `w.Add(len(xs))` just before `for … := range xs`, for a slice `xs`, with one such `go` statement in each pass), and `w.Wait()` as a statement of the function body with no `return` before it; `w.Go(func() { … })`; or `defer close(c)` first in the goroutine and `<-c`.
  `net/http` can read the body of a request after the call that sent it returned (issue #1544).
  So a function that sends one is an error if the body can be a reader of the caller (`http.Post(url, "", r)` for a parameter `r`) or have a `Read` method of the program.
  A body that the function makes of its own bytes, such as `bytes.NewReader(b)`, is accepted.
  It can also call code of the program then (issues #1681 and #1686): a function in a field of an `http.Server`, an `http.Transport`, an `httptrace.ClientTrace`, a `net.Dialer`, a `net.Resolver`, a `net.ListenConfig` or a `tls.Config` counts as code that runs later.
  The library calls a value in a field of another struct before the call returns, such as the `Transport` of an `http.Client` or an `httputil.ReverseProxy`, so it counts only if it starts code that runs later itself.
  It counts where the body, or a function that it calls, puts it in the field, also if nothing uses the client then.
  A method value counts as the function (`f := q.Do; go f()`), also in a value that the body gives to a function with such code (`w := &W{q.Do}; w.Go()`), and a deferred `w.Go(…)` runs after the wait.
  After a panic or `runtime.Goexit` the body does not wait, so it is also an error if the body, or a goroutine that calls such a body, calls `recover`, or if the function has `//lean:may_panic`.
  A goroutine that only reads is accepted.
- **A value registered in the library** (issue #908): an assignment to a variable of the standard library or of another module, or to a part of it (`http.DefaultTransport = t`, `http.DefaultClient.Transport = t`), and a call of `slog.SetDefault`, `log.SetOutput`, `flag.Var`, `http.Handle`, `sql.Register` or `expvar.Publish`, gives the library code of the program that it can run later.
  It is an error if this code uses the state or writes a parameter.
  This check knows only a direct call of these functions: the equal forms, such as `log.Default().SetOutput(w)` and `f := log.SetOutput; f(w)`, are accepted here (below).
  For `log`, `flag`, `rand.Reader` and the tables of issue #1438, a function that runs the code is then the error.
- **Plain memory as a node.** A body can write its argument as a node of a `//lean:heap` type: `(*P)(unsafe.Pointer(z)).N = 40` for a `z` that is not a `*P`. go2lean follows no use of a node, so it takes such a conversion as a write of all of the argument, and the caller gets a value that no proof knows (issue #1168).
- **Memory of a parameter with another type** is an error in a result, or in a parameter that has a place for it:
  `unsafe.Slice((*byte)(unsafe.Pointer(&s.n)), 8)` gives the bytes of the number `s.n`.
  The checks of shared memory go by the types, so they would not see that `s.n = 5` changes the slice.
  So is a string that `unsafe` makes from the memory (`unsafe.String(&b[0], len(b))`), or the bytes of a string (`unsafe.Slice(unsafe.StringData(s), len(s))`): in the model a string shares no memory.
  A pointer from `reflect` can have any type, and so can `(*T)(s)` for two structs with the same fields (issue #1205).
  A body with `unsafe` can give back memory with the type that it had (`unsafe.Slice((*byte)(unsafe.Pointer(&s.b[0])), n)` for a `[]byte`), numbers that it read, or a copy (`string(b)`, `strings.Clone(x)`).
  It can use such a string itself: `strconv.Atoi(unsafe.String(&b[0], len(b)))`, `m[unsafe.String(&b[0], len(b))]`. go2lean takes it that a function with no body, which can be assembly, can change the type.
  If the memory goes to a place in the body that go2lean does not follow, such as the result of a function literal, the memory can have another type there if the body, or a function that it names (directly or not), uses `unsafe` or `reflect`, converts a pointer to a struct to one of another type, or has no body.
  `strconv.Unquote`, `UnquoteChar`, `QuotedPrefix` and `fmt.Errorf` (its format) give back a part of a string and not a copy; go2lean takes it that the other functions of `strconv` and `fmt` copy.
- **A pointer from a number** (issue #910): a body that makes a pointer from a number is an error, also in a function of the program that it calls, or a method that a library calls for it (`Less` in `sort.Sort(x)`). The number can be the address of memory that the model does not connect with this call. These forms are errors:
  - `unsafe.Pointer(uintptr(a))`. A number that comes from a pointer in the same function is accepted (`unsafe.Pointer(uintptr(unsafe.Pointer(p)) + 8)`), and go2lean does not check arithmetic that takes the pointer out again (`u - u + uintptr(a)`).
  - An address that is a constant, or an offset from a nil pointer: `unsafe.Add(nil, a)`. go2lean sees only `nil` itself, and a variable that starts as nil, also if each path gives it a value later. It does not see that a field, an element, a parameter, `*new(*T)` or the result of a call is nil.
  - A read of a pointer where the memory has a number, or where go2lean does not know the memory: `*(**byte)(unsafe.Pointer(&a))`.
  - A write of a number, or of another type of pointer, over a pointer:
    `*(*uintptr)(unsafe.Pointer(&p)) = a`, `(*reflect.SliceHeader)(unsafe.Pointer(&s))` with a write of `Data`.
    A conversion to such a type is accepted only if the code reads through it, with `*q`, `q.f` or `q[i]`: a call that gets the pointer is an error.
    An `unsafe.Pointer` parameter can point to a pointer, so a write through it is an error too.
  - `reflect.NewAt`, and a conversion of an `unsafe.Pointer` to a type parameter.
  - A write of the bytes of a string, which can be the memory of a slice (`x := *(*string)(unsafe.Pointer(&s))`): through `unsafe.StringData(x)`, or a view of the string as a slice or a pointer. go2lean follows the bytes to a function of the program that gets them or gives them back, and it is an error if it loses them.

  So `*(*string)(unsafe.Pointer(&b))` for a `[]byte`, the bits of a float, `(*uint32)(unsafe.Pointer(&b[0]))`, a read of the length of a slice and a hash of `unsafe.Slice(unsafe.StringData(s), len(s))` are accepted. go2lean takes it that an offset stays in the memory of the pointer or the slice that it comes from (issue #1325). It does not look at assembly, or at a function of another module.
- **The methods of an error that the function gives** (issue #905): the function can give an `error`, or another interface of the standard library, and the model of `errors.Is(err, t)`, `err.Error()` or `w.Write(b)` has no effect on the state.
  So it is an error if the program has a type that can be the value, with such a method (`Error`, `Is`, `As`, `Unwrap`, `Format`, `GoString`, or a method of the interface) that uses a package-level variable that changes or the heap, writes its receiver, or reads an input, or with a `Write` that writes its argument (issue #1396: the documentation of `io.Writer` says that it must not, and in the model of `w.Write(b)` the slice `b` stays the same). go2lean does not look which type the body gives.
  A logger can also get such a writer from `SetOutput` in a trusted body or in an `init` function, so `log.Writer()` and `l.Writer()` are errors in a program that has one.
- **The memory of an error that the function gets** (issues #942 and #1392): the function is an error if it can write the value behind an error in one of its parameters: `e.(*E).n = 7`, or `errors.As(err, &p)` and then `p.Op = "zz"`. The model of an error is a value, so the caller would keep the old one. A function that only reads the error is accepted.
- **The memory of a value that the function recovers** (issue #1419): the code that panics can have this memory too, for example `panic(err)` with a pointer behind `err`.
  So it is an error if the function, or a function that it calls, can write the memory of the value of `recover()` (`recover().(*E).n = 7`), keep it, or give it back as anything but an error.
  This is so also if the function itself makes the panic.
  The function can read the value, print it, wrap it, panic with it again, and give it back as an error.
  In translated code, a `panic` with an error that has a function in it is an error: the function can give memory of the program.
- **An append to a slice parameter** is an error, also `s[:cap(s)]`: the write after the end of the slice changes a longer slice of the caller. Append to a copy (`append([]T(nil), s...)`), or take a pointer to the slice. An append to a full slice expression with the length as its capacity, `append(s[:len(s):len(s)], x)`, is accepted: it writes nothing after the end.
- **Another parameter with memory in it** (a struct with a slice, an array of pointers, an interface of the package or `any`, a type parameter) that the body can write is an error, as the function cannot give its final value back.
  A method call on a parameter `j J` is fine if `J` is an interface of the package, no method of the program with that name writes, and the package has no other value with that method.
  A parameter that is an `error`, an interface of the standard library or a function can change: the model has no memory for it.
- **A result that hides a parameter** is an error (issue #909): an `error`, a function or an interface of the standard library has no memory in the model, so go2lean would not see that another trusted function writes the parameter through it.
  This is so for each function with a parameter that it can write or share, and a result with a function or with an interface of the standard library other than `error` in it (`func F(b []byte) io.Writer { return bytes.NewBuffer(b) }`).
  The same holds for `func F(b []byte) io.Reader { return bytes.NewReader(b) }`: another trusted function can take the `*bytes.Reader` out again, and it reads what the caller writes in `b` later (issue #1534).
  A `*bytes.Reader` that the function gives back is a second name for `b`. One that stays in the function is no problem, also if it gives back an error of a call that got the reader (`http.Post(url, "", bytes.NewReader(b))`).
  For an `error` it is so if the body puts the parameter in the error; and, if an error can hold the parameter, for each parameter that the body writes, gives back, or gives to a function that go2lean does not follow.
  An error can hold it if the program has an error type with a slice, a map, a pointer, a function or an interface in it, or imports a package of the standard library with an error type that has a place for the memory (`exec.ExitError` for a `[]byte`), or if the parameter has an interface, a type parameter or an error type in it.
  The same holds for another parameter that is a slice, a map or a pointer with such a value in it.
  So a program that declares an error type with such a place (`type E struct{ Path []string }`) cannot have a trusted function that writes a parameter and returns an `error` (`json.Unmarshal(b, p)`, `rand.Read(b)`), also if no code makes an `E` (issue #912): go2lean does not see each way to put memory in it (`reflect`, `encoding/json/v2`, code that the library calls).
  A type with only numbers, strings and other errors in it (`type E struct{ Line int; Err error }`) has no such place.
  In a program that declares no such type, the function is accepted if it only writes the parameter and no code of the program makes or fills such an error of the standard library (`&exec.ExitError{Stderr: b}`).
  If the function of the other package calls a method of an interface of its own, go2lean counts what the methods of this package do, and those of the types in the arguments of the call.
  If the program has no such type but the function has a parameter with a function or an interface in it (`r io.Reader`), go2lean looks for the methods of the program that give the memory of their argument back in an error, a function or an interface (`return 0, my(b)` in a `Read`, issue #978), in the types that the package sees.
  If there is one, it is an error to give its value to an interface of the library in a trusted function, and to call a method or a function of the library with that memory next to an interface (`r.Read(b)`, `io.ReadFull(r, b)`) in a function that go2lean translates.
  A package that imports the function can still give it such a value, such as a `Read` that gives its argument back in an error: a contract is for a caller that does not (issue #1161). You must check it for code of another module, and you must check that no package fills an error of the library through `reflect`.
  If the program declares such a type, return a `bool`, a number or a string from the trusted function, and make the error in code that go2lean translates.
  A function literal that reads a parameter is such a result too: the caller can write the parameter before it calls the function.
- **A function that the body gives to the translated code** (issue #1393) must not write its arguments, or keep them for a later write: a function value of the model never does.
  This is so for a result (`func writer() func([]byte) { return func(b []byte) { b[0] = 7 } }`), for a place that a parameter reaches (`p.f = fill`), for an argument of a function that the body gets (`g(func(b []byte) { b[0] = 7 })`), and for the body of a loop over an iterator that it gets (`for b := range seq { b[0] = 7 }`).
  A named function, a method value, and a function of the library or of another package are errors in the same way, and so is `slices.Collect(seq)`, which keeps what the iterator gives.
  A function from a place that go2lean does not look into is an error too: a variable of another package, also a part of one (`dep.Table[0]`), a type assertion, and memory that other code can fill through an interface (`errors.As(err, &f)`) or through a function value.
  If a type parameter can bring one out (`func Get[T any]() T`), the call with such a type argument is the error.
  A function that reads its arguments, or writes a copy, is accepted, as is one that the body only calls itself or gives to a function that only calls it (`slices.SortFunc(b, cmp)`).
- **The state** (the package-level variables that change, `//lean:heap` nodes, and the state of other packages) can change by each function that the body names, also through a hook variable; by each method of the program with the name of an interface method that it calls; and by the methods of a value that it gives to the standard library in an interface (`sort.Sort`, `json.Marshal`, `reflect`).
  A node of the heap can change by a write to a field, by a call of the standard library that gets the node and does not only read, and by each use of a pointer to it that has another type than `*T` (a conversion, an embedded field, a type parameter) or of `unsafe`.

- **A lock or a wait** (issues #1183 and #1556): during a call of a function that acquires a mutex or an atomic, or that waits, another goroutine can change the shared memory of the caller with no data race.
  So such a call is an error in a function with a parameter that can reach shared memory.
  This is so for a `Lock` or a `Load` of what the body does not make itself, a use of a channel that comes from another place (also `ctx.Done()`), and a `Wait` of a `sync.WaitGroup` or a `sync.Cond`, in the body or in a function of the program that it calls.
  What the body makes and waits for itself is accepted, and so are the channels of package `time`.
  In the functions that a trusted function calls, also in another package, go2lean does not ask which form the wait has: each use of a package-level variable that can hold a mutex, a channel, a context, a function or an interface with one of them counts, and so does a mutex or the like that the trusted function gives to one that acquires it.
  A comparison with `nil`, `len`, an assignment of `nil` to the variable, and an unexported `var now = time.Now` that nothing changes do not count.
  An interface counts, since another package can put a type of its own in it, unless the variable is unexported and gets only values whose type go2lean sees, or the interface has only unexported methods.
  A pointer to an integer counts as a mutex does if a function of the program uses a function such as `atomic.LoadInt32`.
  Something that the body makes and gives to other code through such a variable (`cur.Store(&c)`) counts too.
  A mutex or an atomic in a struct that the function gets (`s.mu.Lock()`) guards that struct, as in the translated code: the caller gets a new struct back, and keeps its other memory.
  The code that the program registers in `log`, `log/slog` and `flag` counts too, such as the `Write` of a writer that `log.SetOutput` got: a function that can run it is an error if it has such a parameter and the code acquires or waits (issue #1640).
  A mutex that is a field of the writer counts as one that guards only the writer.

- **A wait in another module** (issue #1183): that a trusted body hands no memory of the program over through the data of another module is an assumption, whatever form that has ([trust.md](trust.md)).
  go2lean finds the plain forms, as a help: it reads the functions of other modules that a trusted function calls, and the functions that these call.
  There it counts a use of a channel, a `Wait` of a `sync.WaitGroup` or a `sync.Cond`, a context, and a package-level variable that holds one of these, if the code did not make it itself.
  A mutex or an atomic that the program gives to such a function counts too, and so does a function that returns with a lock of its own, such as the `Lock` method of a mutex type of that module.
  A package-level variable that can hold a function counts if a function value of its package can wait, such as a literal in the first value of the variable, in `init` or in a table.
  A lock that the function lets go of, a `sync.Once`, a `sync.Map`, a `sync.Pool` and an atomic in the data of the other module do not count: many modules have a cache with one.

**What go2lean does not see, and you must check:**

- a value or a function that the body registers in the library where go2lean does not know the registration: a table of the library that is not in the list of issue #1438 (see "Code in another table of the library"), or a value that `reflect` puts in one.
  For the registrations that go2lean knows, in each form (`log.Default().SetOutput(w)`, `f := log.SetOutput; f(w)`, `flag.CommandLine.Func`, `http.DefaultServeMux.HandleFunc`, `rpc.Register`, `httptest.NewServer`), a function that can run the code is an error if the code changes the state or memory that other code can have (issue #908);
- a write after the return by a function of the library that runs code later and is not in the list `runsLater` (`internal/translate/trustedkeep.go`), or by a function of another module;
- the memory of a parameter in an `error`, a function or an interface of the standard library that a function of another module makes, with a type that the program does not see: the body must not give it back or put it in a parameter (issue #909);
- a function of the standard library or of another module that keeps an argument in another one and is not in the list `keepsArgs` (`internal/translate/trustedkeep.go`, issue #911).
  The list is not complete: the `Reset` methods of `bufio`, `bytes` and `compress/gzip`, `log.Logger.SetOutput` and `expvar.Map.Set` are not in it.
  Also, go2lean does not see that a `*log.Logger` writes the memory of its writer, or that a function of another package gives the parameter to a `Write` method of this one that keeps it (`dep.Copy(w, s)` and then `q.X = w.p`).
  For another module go2lean knows only the types: the function can keep the argument in another argument that has a place for it;
- two results of one call that share memory (`return x, x`, issue #913);
- a library function that go2lean does not know, or a slice expression with a bound greater than the length: it must not write after the end of a slice parameter (`bytes.NewBuffer(s)` and then a write to the buffer);
- a wait in a function of the library for a goroutine of the program that changes the shared memory of the caller: the model takes it that there is none (issue #1183, an assumption in [trust.md](trust.md)). Such a wait can be an HTTP request to a server in the same program, a file or a socket that the program writes itself, a read of an `io.Reader` that is an `io.PipeReader`, or a value of the library that holds a value of the program with a lock, such as a `log.Logger` with a writer of the program;
- any concurrency of the body with the data of another module that go2lean does not find (issue #1183): the model takes it that none changes memory of the caller (an assumption in [trust.md](trust.md)). Examples are an atomic, a lock that is let go of, a hook that the program registered there, and a pipe behind an interface;
- a wait on the `C` of a `time.Timer` or a `time.Ticker` that the program made with a channel of its own (`&time.Timer{C: c}`), or in a method of an `error` that another package of the program made (issue #1183);
- the values: two calls of a trusted function with the same arguments and the same state give the same result in the model, if go2lean sees no input in the body.
  **An input** (issue #897) puts the function in `GoIO`, as `time.Now()` does, and then a proof cannot say that two calls are equal: a call of a function of the library that is not in the list of those that give the same result for the same arguments (`internal/translate/samestd.txt` has each function of these packages by name, so one that a new version of Go adds is an input; `math/rand`, `os/exec`, `net/http`, `runtime` are not in it, and some functions of the packages in it are not the same each time, such as `cipher.NewGCMWithRandomNonce`, `context.WithTimeout`, `ast.Inspect` and `Template.DefinedTemplates`, issue #1938), a read of an `io.Reader`, a call into another module, an address printed or taken as a number (`fmt.Sprintf("%p", p)`, `uintptr`), `select`, `go`, and a `range` over a map whose result can depend on the order.
  fmt can print an address in more ways than `%p` (issue #1956), and each one is an input:
  a pointer inside a value (`[]*T`), also as a `*T` with a `String` method in a field that is not exported, because fmt calls no method there;
  an error in such a field, or with a verb that does not print its text (`%#v`, `%d`, or a format that is not a constant);
  a `reflect.Value`; a value of an interface type that is not `error`, also a parameter `x any`; and a template whose data has a pointer, a map, a slice or an interface in it.
  The results of `fmt.Print`, `Printf` and `Println` are an input if the body uses them, and so is each use of `os.Stdout` and `os.Stderr` (`bufio.NewWriter(os.Stdout)`), because another goroutine can close the file.
  A comparison of two addresses is an input too (#1381), since two pointers to equal values are equal in the model:
  `==`, `!=` or a `switch` of pointers, channels, interfaces or structs that hold one, a map or a `sync.Map` with one in its keys, a generic function or type that can compare one (`slices.Contains`), and `errors.Is`.
  It is no input to compare with nil, with a `//lean:heap` node, or with an error of a package-level variable such as `io.EOF`.
  Something of a slice that the model does not have is an input too, since two arguments that are equal in the model can differ in it (issue #988):
  `s == nil` where an empty `s` can be nil or not (also as `switch s { case nil: }`, `unsafe.SliceData(s)` and `unsafe.StringData(x)` other than in `unsafe.String` or `unsafe.Slice` with the length of the same variable or field (`unsafe.String(unsafe.SliceData(s), len(s))`), and `(*[0]int)(s)`), `cap(s)`, and a value that can have an empty slice in it given to `json.Marshal` (`null` or `[]`), `xml.Marshal`, `asn1.Marshal`, `ast.Fprint`, `json.RawMessage.MarshalJSON`, a template, a function of `reflect`, or `fmt` with the flag `#` or a format that is not a constant.
  A method `Encode`, `EncodeElement`, `Execute`, `ExecuteTemplate` or `MarshalJSON` of an interface is one too if an argument (for `MarshalJSON`, the receiver) can hold a slice, also of an interface of the program such as `interface{ Execute(args []string) error }`: a value of the library can be behind it.
  It is no input if the results of the `Marshal` are dropped, or if the body only calls methods such as `Len`, `Index` or `SetInt` on `reflect.ValueOf(s)`, in one expression.
  A package-level variable of another package of the program is an input too (issue #1897) if it can change and is in no model, such as a `bytes.Buffer`, a pointer, a function or an `any` (go2lean gives an error at the variable in its own package), also if another function that the body calls reads it.
  A function with no result that can panic (`//lean:on_panic`, `//lean:may_panic`) is an input as the others are, since a caller that recovers sees the panic (issue #1898).
  A trusted function that reads an input cannot give a function value: a function value of the model gives the same result for the same arguments.
  The same holds for the capacity and the header of a slice that the function gets (issue #1076):
  `s[:n]` with an `n` that is not visibly at most `len(s)`, also of an element (`s[0][:2]`), of a field (`p.s[:2]`, issue #1530) and in a helper;
  `Cap` and `Available` of a `bytes.Buffer`, `Cap` of a `strings.Builder`, and a method `Cap() int` or `Available() int` of an interface;
  and a read through `unsafe` of the pointer or the capacity in a slice or a string, or of any pointer as a number (`*(*uintptr)(unsafe.Pointer(&p))`).
  go2lean compares the words of the two types at the place where the pointer goes, so the length of a slice, a field next to one, and a slice that the code sees as a string are no input.
  If it does not see what the code does with the address of a slice, that is an input too.
  A helper that gets the address of a value, also in a struct, a slice or an interface, and reads outside of that value with `unsafe` (`unsafe.Add(unsafe.Pointer(p), 16)` for a `p *int`) is an input as well, because the capacity of a slice or an address can be there (issue #1674).
  An offset or a size that go2lean does not know counts as outside, also for a type parameter. A read of the elements of a slice or the bytes of a string does not count, and neither does a plain assignment there, which is a write.
  `p.s[:n:len(p.s)]` is no input: Go panics if `n` is more than the length.
  A bound is visible too if a `//lean:requires` of the function says `n <= len(s)` or `len(p.s) >= n`, alone or with `&&`, for a parameter `n` and a slice that the body does not change.
  A function value with a state, such as `n := 0; return func() int { n++; return n }`, is an error for the same reason (issue #1077): a trusted function that can give the translated code a function (in a result, in memory that it writes, or as an argument of a function that it gets) must have none in its body.
  Such a function is a literal that writes a variable or the memory of a variable outside it, or gives that memory away, or that uses a channel; a method value of a receiver that the method writes; a function from an interface, an error or another module; or the body of a `range` over a function that can stop the loop.
  You must check that a function of the list is used so: the environment does not change, and a method of the library does not depend on something else than its receiver and arguments.
  The order of a map is an input also in `for _, x = range m` with `=`, and in `maps.DeleteFunc` and `maps.EqualFunc` (issue #897). These two are no input with a function literal that does the same in each order: it assigns only its own variables, reads no slice, map or pointer from outside (the map itself changes), and has no loop, no index, no type assertion, no division by a variable and nothing else that can panic. It can call conversions, `len`, functions of `cmp`, and the functions of `strings`, `strconv`, `unicode` and `unicode/utf8` that only read and cannot panic.
  A function of `fmt` as a value (`f := fmt.Sprint`) is an input, and so is `reflect.DeepEqual` of pointers, slices, maps or interfaces that can have a float or a function behind them: two equal addresses are equal, also with a NaN there.

**The default frame.** The translator adds to each postcondition what the function does not change, from the code: the world, if the function does no input or output; each store that it does not write (`h.heapT = h0.heapT`); for a store that it writes but where it makes no node, that it makes no node (`h.heapT.next = h0.heapT.next`) and that each field that it does not write keeps its value in each node.
A function that makes nodes of a type gets no frame for that store.
A loop gets the same frame in its invariant, from the heap before the loop.
The proof of the contract proves the frame, so the frame is not trusted.
The frame of a `//lean:trusted` function is a part of its axiom, and go2lean makes it from what the body can do (above).

**Where the state is unknown (issue #1161).** A caller can give an `error`, an `io.Reader` or another value of an interface of the library whose method writes the heap or calls a function of the package that changes a variable.
So in a function that uses the state, a call that can run such a method makes all of the state unknown: the model of the call is `Heap.outside Mem.unknown (…)`, where `Mem.unknown` is an `opaque` function with no axiom.
The function gets no frame, and neither does a function that calls it. It runs with the world of the inputs, as a function that reads an input.

- *Which calls.* A method of such a value (`err.Error()`, `r.Read(b)`), a function of the library that gets one (`io.ReadFull(r, b)`, `errors.Is(err, X)`, `fmt.Errorf("%w", err)`, `fmt.Fprintln(w, …)`), and a function of the program, also a `//lean:trusted` one or one of another package, that does one of these.
- *Which values.* A parameter or the receiver, a package-level variable that changes (also one of another package, and one that only another package of the module writes), a value from a field of a node, and each value that can have one of these in it: a struct, a slice, a map, a pointer, an `any`, a wrapped error, or the result of a call. A value that the function or the program made is known (`errors.New("a")`, `io.EOF`, `bufio.NewScanner(strings.NewReader(s))`, `os.Stderr`). A value of an interface of the program is known only if no type of the program for it can hold a value of a caller: `type box struct{ e error }` with a method of the interface can. A function value of the program counts too, if it gets such a value as an argument, or if it is a method value or a literal that has one. If code of the program asserts a value to an interface of the program (`err.(interface{ Poke() })`), each value of such an interface can be one of the caller. The same holds for an assertion to a type parameter. So a call of a method of such an interface, and a `range` over one, can run code of the caller, also if the program has a method with that name. A `//lean:trusted` function that can run a method of such a value has no frame: its contract says nothing of the state after it, unless you write it (issue #1885).
- *What a contract can say.* What the function writes after the call (`count = n`), its results and its arguments. A loop invariant cannot say that the state stays the same if the body has such a call. See `examples/outside`.
- *Errors.* Such a call in a function literal, a `defer` or a `go` statement, a call that writes a part of the state through an argument (`io.ReadFull(r, buf[:])` for a package-level `buf`), and a read of the state in the same statement (`count + len(err.Error())`), because Go does not say which is first.

**Definitions for contracts (`//lean:def`).** A contract can call a function of the package whose comment has `//lean:def` and a Lean body after it, on one or more lines:

```go
// nodes are the nodes of the list from its head.
//
//lean:def h.heapNode.reach Node.next (Heap.at! h l).head
func (l *List) nodes() []*Node { … }
```

go2lean makes a Lean definition with that body:
`def List.nodes (h : Mem) (l : Option (Ref List)) : _root_.List (Ref Node)`.
The body can name the parameters and `h`, the heap.
A body that names `h0` (the heap at the call) is for postconditions and for the invariants of loops: the definition takes both heaps, and it cannot be called in a precondition or `old(…)`.
A generic function gives a generic definition, with the instances of its constraint.
The type of the result: `bool` is `Prop`, an integer is `Int`, `[]*T` is a Lean list of addresses (`len` of it in a contract is its length), and Lean infers the others.
The arguments in a contract are variables, fields, constants, `nil`, `old(…)` of one, or calls of other definitions whose result is not a `bool` or an integer.
If the parameter is an `any`, the contract puts the argument in it as Go does: `nil`, an integer, a string, a `bool`, an `error`, or a struct or a named type that has [a form in an `any`](#any-and-type-assertions).
Another value (a slice, a pointer, a float, a value of an error type) is an error there, and so is a value of a type of its own for a parameter that is another interface.
The code cannot call a `//lean:def` function, and go2lean does not translate its Go body: a contract means the Lean body, and the Go body is for tests.
The default proof (`go_verify_heap [F, defs…]`) unfolds the definitions that the contract calls.
See `examples/stack` and `spike/heap`.

**Proofs.** `go_verify_heap` is the default proof of a function that uses the heap.
Two pointers of a contract can be one node, and the proof looks at both cases: after `a.v = 1; b.v = 2` it shows `b.v == 2 && (a == b || a.v == 1)`, and not `a.v == 1`. Say `a != b` in the `//lean:requires` if the function needs two nodes.
In a proof by hand, `go_mem` puts each verification condition in a form for the next steps: it substitutes the heap at the call and the addresses that two loads of one pointer give, names the facts (`hF`: the postcondition of the call of `F`; `hif`: a branch condition; `hsome`: the address of a pointer; `h1`, `h2`: the heaps after the calls), and closes a path whose small facts contradict each other (a branch whose condition is false).
`go_spec F.correct` makes the form of the contract that `vcgen` uses at a call of `F`.

The translator rejects (issue #90):

- `//lean:heap` on a type that is not a struct (for a generic type see "A generic node" below),
- a value with a node of a marked type of another package in it, in the code of a sequential function, a signature or a contract (issue #1785): the nodes are in the state of that package, and the model of the importer does not see its writes, if go2lean cannot copy them (see ["The nodes of another package"](#the-nodes-of-another-package)).
  A struct of that package with a node in a field (`type List struct{ Head *Node; Len int }`) is fine as long as nothing reads the field (`l.Len`, not `l.Head.V`).
  Put the code that reads the node in the package of the type,
- a field of a marked type that is a value of a marked type (other than a node that the code only uses by its address and its fields, see ["A node in a node"](#a-node-in-a-node) below), an `error`, an interface other than `any` (see "An any in a node" below), a function, a channel, a pointer to a type that is not marked, or a library type with a state (such as `sync.Mutex`); a `time.Time`, a `time.Duration`, a `time.Month` and a `time.Weekday` are fine, as the model of each is a plain value, and a `time.Time` has no location in it,
- a value of a marked type (`var n Node`, a parameter `Node`), and `*p` of a node with a slice, a map or a pointer,
- a pointer to a marked type as an interface value (also as `any` and `error`),
- a use of the heap in a function literal (with one exception, below), and a function that uses the heap as a function value,
- a call that can run a function value that go2lean does not see (a parameter, a field, an element), in a function that uses the heap or a package-level variable that changes, except in the forms under "A function value of the caller" below: a caller can give a function that writes the state, also if the call gives it no node (issue #1151).
  This includes a call of a function with no state that runs its parameter or a field (`each(xs, f)`, `d.Do()`), `slices.IndexFunc(xs, f)`, and a function value that comes back from a generic function (`id(f)()`).
  A literal, a named function, and a local variable or a result that only holds these are fine (`each(xs, func(x int) int { … })`).
  For another one, call it in a function that does not use the heap, and pass the result,
- a new node in the declared value of a package-level variable (a function can write a node to a variable: see "Package-level variables that change"),
- a write through a pointer read from the heap with a value that calls a function that uses the heap (Go reads the pointer first),
- an assignment of two or more values where a target is in the heap (`e.prev.next, e.next.prev = e.next, e.prev` is fine, see below), if it has a call other than `len`, `cap`, `min`, `max`, `new` and `make` that is not one of "Two or more calls in one statement" above, if another target is not a variable, `_` or a place in a node, if it writes an element of a slice or a map of a node and also a slice or a map (`n.xs, n.xs[1] = nil, 5`), and in the init or post statement of a `for`,
- in a contract: `length(p)` (only in the `//lean:decreases` of a loop or of a function that calls itself), a read of a node in a function that does not use the heap, and a `return` in a loop of a function whose contract reads the heap (the invariant would need the contract for each heap; return after the loop),
- for `//lean:def`: another directive on the function, no Lean body, not one result, a `...` parameter, a parameter named `h` or `h0`, a call in code, and an argument that is not one of the forms above.

**Two or more values in one assignment (issue #1566).** `a.v, b.v = b.v, a.v`, `x.r, y.l = y.l, x` and `prev, cur.next, cur = cur, prev, cur.next` translate.
Go first reads the pointers and the indexes of the targets and the values, and then writes from left to right. A write that panics leaves the writes before it.
go2lean rewrites the statement to this: `p := e.prev; p_1 := e.next; v := e.next; v_1 := e.prev; p.next = v; p_1.prev = v_1`.
So the rules of a single assignment hold for each value: two nodes cannot change their slices or maps (`a.xs, b.xs = b.xs, a.xs`).
A new slice or map whose elements read a node is an error here (`n.v, n.xs = 1, []int{m.v, 2}`): its value goes to a variable first, and a node takes only a new one. Write it as an assignment of its own, before the others.

**A function value of the caller (issue #1566).** A function that uses the state can call a function value that go2lean does not see: `t.less(k, n.Key)`, or `visit(n)` for a parameter `visit`.
The function can read and write all of the state, so the result and all of the state are unknown after the call, as after a method of a caller's `error` (see "Where the state is unknown"): the model is `Heap.outsideResult Mem.unknown (…)`.
Two calls with the same arguments can give two results.

- *What the function can get and give.* An argument can be a number, a string, a node, or a value of a type parameter or an `any`, and not a slice, a map, another pointer or a function. A result can hold no memory other than a node.
- *What a contract can say.* `//lean:requires forall a, b int :: returns(less(a, b))` says that the function returns. **It is a promise about each state of the heap and of the variables, and each call**, also if the function reads them: the caller must give a function that always returns. What `less(a, b)` is in the contract says nothing about the result of a call in the code. So a proof can show that the code does not panic, that a loop ends and what the function writes after the last call, and not that a search finds a key.
- *A function that calls such a function* has no frame either, also for a generic function, whose own state is only a part of that of the package.
- *Errors.* A call in a literal, a `defer` or a `go` statement, and a read of the state in the same statement (`n.N + f()`), because Go does not say which is first.

**A read of the heap in the literal of `sort.Search`.** `i := sort.Search(len(p.edges), func(i int) bool { return p.edges[i].label >= c })` is accepted: the literal runs only during the call, and nothing writes the heap then.
The model takes the heap before the statement, and the literal reads it (`Heap.loadAt`).
The statement must be an assignment of this call alone to a variable.
The body of the literal must be one `return` of an expression that only reads variables, fields and elements and computes with them, and the same goes for the first argument.
A call other than `len` or a conversion, a new node and an address are errors there.

### A generic node

A generic struct can be marked `//lean:heap` (#1566):

```go
//lean:heap
type node[T any] struct {
	value T
	next  *node[T]
}

func (l *List[T]) Push(v T) { l.head = &node[T]{value: v, next: l.head} }

func Two(a, b int) int {
	l := &List[int]{}
	l.Push(a)
	l.Push(b)
	return l.Top()
}
```

A function that uses a generic node runs in a heap of its own, `MemOf T`, which has the nodes for its `T`.
Its contract holds for each `T`, and can read the nodes.
A function with no type parameters runs in `Mem`, which has a store for each instance that it and the others use (`node[int]`, `node[string]`).
It calls the generic functions through a view of that store.

The rules:

- The generic marked types of a package have the same type parameters, with the constraints `any`, `comparable` or `cmp.Ordered`.
- A function that reads, writes or makes a generic node has exactly these type parameters, in the same order (`func swap[A, B any]` does not fit a `node[T any]`).
  It uses the nodes and the functions of the heap at its own type parameters only: not a `node[int]`, a node of a type that is not generic, or a package-level variable that a function changes.
- Another function gets to the nodes only by a call.
  It cannot read `l.head.value` of a `List[int]`, also not in its contract, and it cannot make a `node[int]`: `node[int]` and `node[int64]` are one type in Lean, so the type of an address does not say which store it is in.
- The type argument of such a call has no memory in it: not a slice, a map, a pointer (also to a node), a function, an interface, or a struct or an array with one of these.
  The node would share that memory with the caller.
- The struct has a field with a size for each `T`: `type box[T any] struct{ v T }` is an error, because `box[struct{}]` has size zero.
- A `//lean:trusted` function cannot use a generic node, or call a function that does.

A package can use its own generic nodes only.
A call from another package is an error (#598).

### A node in a node

A linked list often has a node as its root, as `container/list` has:

```go
//lean:heap
type List struct {
	root node // the code uses &l.root, l.root.next and l.root.prev
	len  int
}
```

go2lean makes `root` a pointer before the translation: `&l.root` becomes `l.root`, and `new(List)` and `&List{…}` also make a new node for `root` (issue #1850).
In Go `&l.root` is one address for the whole life of `l`, and so is the pointer, as nothing sets it again.

This needs each use of `List` and of `root` to be one that go2lean knows:

- `&l.root`, `l.root.f`, and `l.root.M()`;
- `*List`, `new(List)`, and `&List{…}` with the names of the fields and no value for `root`.

With any other use in the package, the field is an error that names the line: a copy or a write of `l.root` or of `*l`, a variable or a slice of `List`, a literal in `[]*List{{…}}`, `List` as a type argument, an embedded node, a node in a node in a node, and an import of `unsafe` or `reflect`.

A contract reads `l.root.f` and `&l.root`.
The model does not know that `&l.root` is not nil, or that two lists have two roots, so a contract that needs it says it: `//lean:requires &l.root != nil && &l.root != &m.root`.
Each is true in Go.
A contract cannot compare the nodes themselves (`l.root == m.root`).

`run-diff` and `refute` do not make such a list, so they skip a function that gets one.
A function that makes it itself runs.

### The nodes of another package

A package can use the `//lean:heap` nodes of another package of its module, as a cache uses the list of a package `internal` (issue #1850):

```go
type Cache struct {
	l *internal.List
}

func New() *Cache { return &Cache{l: internal.NewList()} }
```

go2lean copies the nodes into the importer before the translation.
The model of the cache has the types `internal_List` and `internal_Node` and the function `internal_NewList`, and its state has their stores.
The copy has the marked types, all their methods, and the functions that use a marked type and that the importer calls.
Each importer has a copy of its own, with its own proofs: the proofs in `internal` say nothing about it.

**A package in the middle** (issue #1902). The package with the nodes can be one step further away: in golang-lru, `Cache` has a `*simplelru.LRU`, and that struct has the nodes of `internal`.
`simplelru` marks no type of its own.
Then the importer gets a copy of the struct types of `simplelru` that have a node in them, with their methods and the functions that use them, and of the nodes of `internal`.
This also works with more than one package in the middle.
go2lean makes this copy only if the importer needs it: if it uses a generic type or function of the package in the middle, or has the nodes itself too.
Else its calls run in the state of the package in the middle, and the contracts that are proved there hold.
The rules below are for the types of the package in the middle too, where "marked" is then a struct type with a node in it.
Such a copy can also have a function type with no methods, such as `type EvictCallback[K comparable, V any] func(key K, value V)`.

It is the same program in Go, as nothing sees the name of a node type: a node is never an interface value, and neither is a struct with one in it.
After the copy, go2lean checks that each name and each expression means what it did before.

The node stays an error, with the reason, if

- another type of its package has a marked type in it;
- a package-level variable of its package or of the importer can have a node in it, also in an `any`, an interface or a function: then other code can write the node, and the copy does not see it;
- the importer or a copied function converts a pointer to or from a node (#1730), or a node type has an `Error` method;
- a copied declaration uses another name of its package, such as a variable, a constant, a type that is not marked, or a function that has no node, or uses `reflect`, `runtime` or `unsafe`;
- a copied function has a `//lean:` line other than `requires`, `ensures`, `invariant`, `decreases` and `may_panic`, or a contract with a name that one of the two packages declares;
- a struct embeds the node;
- a file of its package has a Go version of its own;
- the importer has a node that it got from a third package: Go has one type there, and the copies are two.

A package can call the methods of a struct of another package that has such a node in it, as it does for the nodes of that package.
But only one package of those in its model can have a copy of the nodes of a package.
With two, a caller could give both the same node, and the model would have two, so that is an error.
The package in the middle has a copy for its own functions, and that is no error if the checked package has its own copy and calls nothing that runs in the state of the one in the middle.

A `//lean:trusted` function can call code that has no model.
So if a program with a copy has one, no other package of it can use these nodes, or have a package-level variable that can have one in it (also an `any`, an interface or a function).
Packages here are those that the checked one imports, directly or not, also those that only a trusted body names, and not the standard library.

`run-diff` and `refute` do not make such a node, so they skip a function that gets or returns one.
A function that makes it itself runs: Go uses the real package, and the model the copy.

### An any in a node

A field of a marked type can be an `any`, or have one in it (`value any`, `[]any`, `map[string]any`), as in the lists and trees of `emirpasic/gods` (#1566).
Not the key of a map.
The heap has the value that the `any` holds, so that value must not change when other code writes memory: after `n.value = S{xs: xs}`, Go sees `xs[0] = 1` through the node, and the model would not.
So in a program with such a node, which is the package and the packages that it imports, these are errors, also where no node is near:

- a type that can hold memory put in an `any`, or taken out of one (`any(s)`, `v.(S)`, `case S:`): a struct or an array with a slice, a map, a pointer, a function, a channel, an `error` or another interface in it, and each of these itself.
  An `any` in the struct is fine, since the rule holds for what that one has.
  An `error` in an `any` is an error too, also `case error:`, but not a value of an error type that holds no memory (`type E struct{ code int }`);
- a function or a variable of another package that can give an `any` to its caller (a result, a `*T` or a `[]any` parameter, a function parameter), if that package and its imports have no such node: then it has none of these errors, and can put memory in an `any`.
  A function that only gets an `any` is fine (`utils.IntComparator(a, b)`);
- a `//lean:trusted` function with an `any` in its signature, also in a node;
- a package-level variable that a function changes and that can reach such a node (`var head *node`): code that is left out of the model could put memory in the node and keep it.

A caller that go2lean does not translate can give any value (`l.Add([]int{1})`).
The code that go2lean translates cannot write the memory in it through the `any`.
It can write it through another argument, so a caller must not give a function a node and a slice that share memory (`l.Add(S{xs: b}); F(l, b)`), as for any two arguments.

## Lean modules for contracts (`//lean:import`)

The Lean body of a `//lean:def` function can name the definitions of a Lean module that you wrote, for example the contract of an assembly routine that another tool proves. Name the module in a comment before the `package` clause, one line for each module:

```go
// Package lz4block compresses blocks.
//
//lean:import Bridge
package lz4block

// fits says that n is a position in dst.
//
//lean:def Bridge.within n.toInt dst.data
func fits(dst []byte, n int) bool { return 0 <= n && n <= len(dst) }
```

`gen` writes `import Bridge` in `<pkg>_gen.lean`. Lake must know the module: put `Bridge.lean` next to `lakefile.toml` and add `"Bridge"` to its `roots` (`gen` keeps it there), or make a `[[lean_lib]]` or a `[[require]]` for it.

`go_verify` stops at the name of a `//lean:def` definition. In the proof, put its meaning, and that of the definitions of the module, in its place first. For a function `F(dst []byte) int` with `//lean:ensures fits(dst, result)`:

```lean
theorem F.correct : F.spec := by
  intro dst
  vcgen [F]
  all_goals simp only [fits, Bridge.within]
  go_vcs
```

Only the `//lean:def` definitions can use the module.
An import can also change what the rest of the file means: an instance of `HDiv Int64 Int64 Int64`, a coercion, a notation for `-`, or a name in the namespace of the package takes the place of the one that go2lean means.
So the generated file ends with `go_check_imports`, which elaborates the file again without the modules and with an unknown value in place of each `//lean:def` definition.
The build fails if a type, a function or a contract is not the same.

A package that calls such a package needs no `//lean:import` line. Its model imports the other model, and so the modules of that one too. So its file also ends with `go_check_imports`: this build elaborates the other model again without the modules, and then the file with that model in place of the real one. This makes the build of the caller slower.

The module can import the model of another package of yours. If a proof uses a `//lean:trusted` contract of that model, name both packages in `go2lean check`: it permits a trusted contract only in a model that it made in the same run.

The translator rejects:

- a line that is not the name of one Lean module, and a `_gen` or `_proofs` module: go2lean imports the models of Go packages itself.

## Standard library packages from their source

`std/` has copies of the Go source of `unicode/utf8`, `unicode` and `math/bits` from Go 1.27.4, with `//lean:` contracts. go2lean translates each one into the library (`go2lean gen -lib`), to `lean/Go2Lean/Gen/`, and the proofs are in `lean/Go2Lean/Proofs/`; the namespace is `Go2Lean.<Package>`.
A call of one of these packages from your code is a call of the translation, and its proof uses the proved contract, as for a package of your program.
A Go test in each copy checks that it gives the same results as the standard library; the differential test runs each translation in Lean.

- `unicode/utf8`: the code is not changed. The contracts: no function panics, the size of a decoded rune is from 0 to 4 and not more than the input, and `RuneLen` and `ValidRune` are exact.
- `unicode`: the functions in the first table, and the tables that they use.
  The changes, so that go2lean can translate it: a table is a `RangeTable` value and not a pointer, `lookupCaseRange` gives an index, `IsPrint` and `IsGraphic` call `is` for each table, and `CaseRange.Delta` is an array type with no name.
  The tables are of Unicode 17.0.0 (Go 1.27.4).
  With a Go of the same Unicode version, the Go test checks each rune from -1 to `MaxRune + 1`; with another version, it checks Latin-1.
  The contracts: no function panics, and the predicates other than `IsMark` and `ToUpper`, `ToLower` and `ToTitle` are exact for ASCII (`IsSpace`, `IsDigit` and `IsTitle` for Latin-1).
  The kernel checks the facts about the tables that the proofs need: no stride is 0, and each entry of `CaseRanges` has 3 deltas.
- `math/bits`: the code is not changed; the tables are arrays, and `Div`, `Div32`, `Div64`, `Rem`, `Rem32` and `Rem64` are not in the copy. The contracts: no function panics, and the results are in range (for example `Len64` from 0 to 64, `TrailingZeros64(0)` is 64, a carry or a borrow is 0 or 1). `Add32` requires a carry of 0 or 1, as its documentation says.

The other functions of these packages have no model yet.

## Concurrency

A function with `//lean:system` in its doc comment starts a concurrent program.
It and the functions that it starts with `go` become a state machine (`lean/Go2Lean/Conc.lean`): one step is one channel, `WaitGroup` or mutex operation or one `select` of one goroutine, so the steps of the goroutines interleave in each possible order.
A send on an unbuffered channel and its receive are one step.
When the `//lean:system` function returns, the other goroutines can still run:
Go ends the program some time after that, and a goroutine can panic, or have a data race, before it.
A goroutine that waits forever then is not a deadlock.

The model starts at the `//lean:system` function.
If an `init` function of the program waits forever or panics, no function runs, and a proof about one says nothing.
The function `main` is the program, so for a `//lean:system` `main` go2lean also looks at the code that Go runs before it: the `init` functions and the values of the package-level variables, of the package and of each package that it imports, directly or not (issue #1424).
It rejects `main` if this code has something that can wait, panic, go on forever or start a goroutine: a channel operation, `select`, `go`, `panic`, a loop that is not a `range` or a count to a fixed bound, an index of a slice or a string, or one of an array that is not a constant, an assignment to an element or a field, a read through a pointer, a method of an interface value, `append` or `copy` of elements that can hold memory (a slice, a map, a pointer, an interface), a `make` of more than 1 GiB, or a call of a function that is not known to be pure.
It does not look at the `init` functions of the standard library.
Only `make` has a limit of size. go2lean accepts code that needs too much memory, or too long a time, in another way: `new([1 << 46]byte)`, `s += s` in a loop of 60 turns, or a count to `1 << 62`. Such a program does not reach `main`, and the proof is about one that does.

- `go2lean explore` searches all the interleavings and prints the steps to a deadlock, a panic, a data race, a `WAITGROUP RACE` (see "WaitGroup") or a state where a `//lean:always` condition is false, with their Go positions.
- `go2lean run-diff` compares the model with Go: it runs the program many times (`-runs`, 200 by default), half of them with the race detector, with random delays before the statements, with one or two slow statements (each pair in turn), and with more than one `GOMAXPROCS`.
  Each outcome in Go (a panic, a deadlock, a data race, a run that does not end, and the values at the end) must be one that the model has.
  It is a test of go2lean, not of your program: it samples schedules, so it can show that the model is wrong, and never that it is right.
  The report also lists the outcomes of the model that no run had.
  A program starts no new run after a minute with each of the two binaries (with and without the race detector), so it can have fewer runs than `-runs`.
  What it does not compare:
  - Anything, if the model has more than 50,000 states, or if the model has a data race (or an `Add` in a race with a `Wait`): then each outcome of Go is permitted.
  - The values at the end: of the variables that only the entry function has, it compares integers, booleans, strings, and structs, arrays, slices and maps of these.
    Of the variables that goroutines share or that have their address taken, it compares only integers and booleans, each one alone, only without the race detector, and none if the entry function has a `defer`.
    It never compares the fields of a struct that is shared, has a lock in it or is behind a pointer, nor channels and pointers.
    It compares no values if the program calls or starts the entry function again.
  - `run-diff` runs the program in a test of the package. If a `TestMain` ends the process with no error before the program runs, that is an error. For the other functions of such a package `run-diff` reports false differences (`Go: <no result>`, issue #1084): make the `TestMain` call `m.Run()`.
  - `run-diff` and `explore` fail with `Unknown identifier` for a `package main` whose `main` calls the `//lean:system` function (issue #1083): put the program in a package of its own.
- The proof stub `S.safe` proves that no reachable state is deadlocked or panicked (send on a closed channel, close of a closed channel, a negative `WaitGroup` counter, unlock of an unlocked mutex, a read or a write through a nil pointer) or has a data race, on a variable or between an `Add` and a `Wait` of a `WaitGroup`.
- `select` with send cases, receive cases (`<-ch`, `v := <-ch`, `v, ok = <-ch`) and `default`.
  One case that can run is taken, and each such case is a step, so a `select` is also how you write a choice: an environment goroutine sends on a `stop` channel at any point, and `select { case jobs <- j: … case <-stop: … }` takes each branch in some schedule.
  `break` ends the select, and `continue` is for the loop around it.
  `select {}` waits forever. See `examples/cancel`.
  - The `default` case runs if no case can run with the channels as they are. A goroutine at a send or a receive on an unbuffered channel does not stop it: in Go that goroutine may not be at its operation yet when the select runs. So for `go send(ch); select { case <-ch: … default: … }` the model takes each of the two branches, as Go can.
  - Do not use a `default` case to learn that another goroutine has written a variable: in Go, a `default` case that runs because a buffered channel is full (or empty) puts no order between the goroutines.
    After `go func() { x = 1; ch <- 1 }()`, a read of `x` in the `default` case of `select { case ch <- 2: default: … }` is a data race, and `explore` and `S.safe` find it (issue #941).
    For this, the search for a data race, and nothing else, lets the `default` case run also when a case on an open buffered channel is ready and another goroutine is not at its end.
    So it can report a data race for a `default` case that never runs, or that can run in Go only later than the search lets it run (after a receive that orders the variable, for example): use no `default` case there, or a lock.
- **Contracts.** A function with `//lean:requires` or `//lean:ensures` that the program calls has two models: its instructions in the state machine, and the sequential model that the contract is about, also for the functions that it calls.
  So it can use only what a sequential function can (no channel).
  The contract is about a call with separate arguments: a call in the program is an error if the function writes memory that it can reach in two ways: through two arguments, or through a pointer, a slice or a map inside an argument that it writes.
  This is also so for a function that calls one with a contract.
  A call in the program does not have to prove `//lean:requires`: the state machine runs the body, and the contract says nothing about a call that does not meet it.
  A contract on the `//lean:system` function is an error, and so is each other `//lean:` comment that says nothing about the program.
- A call of a function of the package: `f(x)`, `v := f(x)`, `a, b = f(x)`, `var v = f(x)`, and a call with one result in an expression (`if f(x) > 0 && g(y)`, `h(f(x))`, `ch <- f(x)`, `xs[f(x)]`, `return f(x)`, the condition of a loop).
  Go makes the calls of a statement from left to right, and so does the model.
  The function runs in the same goroutine, and it can use channels, `select` and other calls.
  Its parameters and results are integers, booleans, channels and pointers to a `sync.WaitGroup`, `sync.Mutex` or `sync.RWMutex`; results can have names.
  A method with a pointer receiver is a function with the receiver as its first parameter (`c.inc()`, `go c.run()`), also a method that a struct gets from an embedded struct (not from an embedded pointer).
  Errors: `f(g(x))` where `g` has more than one result, `defer f(x)`, a variadic function, a method with a value receiver, and a function that calls itself (the stack must have a bound).
  A function that a concurrent program calls or starts is a part of the state machine, and has an `F.spec` only if it has a contract.
  A type that only concurrent programs name has no model in the sequential code, so it can have a field that the sequential subset does not have, such as a channel.
  If functions or variables that nothing reachable uses name it too, go2lean leaves them out together with the type when the type does not translate.
  If reachable sequential code or a contract names the type, its unsupported field is an error.
- A `panic(v)` call is a step that panics, so it is an assertion at one point of the code:
  `if v <= last { panic("out of order") }` in a goroutine, and `S.safe` proves that no schedule gets there.
  The value of the panic is not in the model, but what Go does to compute it is:
  `panic(n.Add(1))` adds first, `panic(<-ch)` waits, and a read of shared memory in the argument can be a data race (issue #1234), but not a read that `fmt` makes through a pointer (`panic(fmt.Sprintf("%v", p))`).
  The text of the panic (`fmt.Sprintf`, `err.Error()`, `errors.Join`, `s + t`) is not in the model, and its operands are.
  An argument with another call that the model does not have, or with a whole struct behind a pointer (`panic(*p)`), is an error.
- Each `//lean:always <cond>` in the doc comment is an invariant. The stub `S.always_1` (then `always_2`, in the order of the comments) proves that the condition is true in each reachable state (`Conc.Always`, with the condition as `S.invariant_1`). The kernel checks the condition in each state of the certificate (`Conc.cert_always`). See `examples/pipeline`.
  - The condition is a Go expression over the variables of the top level of the body of the `//lean:system` function: the integers, the booleans and the strings, `len(ch)` and `cap(ch)` of the channels, a field of a struct (`c.n`, `p.in.v`), `*p` and `n.Load()` of an atomic value, an element (`log[i]`, `m[k]`), `len` of a slice, an array or a map, with `+`, `-`, `*`, the comparisons, `!`, `&&` and `||`.
    An element that a slice does not have is 0 in a condition, and not a panic.
  - `forall i < n :: cond` says that the condition is true for each `i` from 0 to `n - 1`:
    `forall i < len(log) :: log[i] > 0`. The condition goes to the end of the text, or to the `)` that closes the `(` before the `forall`, and it can have another `forall` in it.
    This is not Go syntax: it is for `//lean:always` only.
    A variable of a nested block (a loop variable) and a variable of another goroutine are errors.
  - A variable has its zero value before its declaration runs: an integer is 0, a boolean is false, and a channel is nil (`len` and `cap` are 0).
  - A state is a point where each goroutine is at a channel, `WaitGroup` or mutex operation, a `select`, a `go`, a `panic`, a read or a write of shared memory, or its end. The assignments between two such points are not states: for `n++; n--; ch <- 1` the condition `n == 0` holds. No other goroutine can see the variables in between.
- Contexts (issue #358; see `examples/shutdown`): `context.Background()`, `context.TODO()`, `ctx, cancel := context.WithCancel(parent)`, `ctx.Done()`, `ctx.Err()`, and a call of the `CancelFunc`: `cancel()`, `defer cancel()`, `s.cancel()`.
  - A `context.Context`, a `context.CancelFunc` (also with the type `func()`) and an `error` are values: they can be variables, parameters, results, fields and elements, shared or not, and a channel can carry them.
    Contexts and errors can be compared with `==`, and a `CancelFunc` with `nil`.
    In a program that calls `ctx.Done()`, `==` of two channels of the type `<-chan struct{}`, or of structs or arrays with one in them, is an error, since two cancelled contexts can have the same channel in Go.
    `ctx.Done() == nil` is not an error.
  - A cancel closes the `Done` channel of the context, and then those of the contexts below it, a parent before its children and the children of one parent in any order.
    Each is a step. So another goroutine can see that the parent is cancelled and the child is not, as in Go.
    When `cancel()` returns, they are all cancelled.
    A second call does nothing more. A child of a cancelled context is cancelled from the start.
  - After a cancel, a `select` with a job and `ctx.Done()` can still take the job: Go takes any case that can run. To rule it out, look at `ctx.Err()` first.
  - Panics, as in Go: `Done` and `Err` of a nil context, `WithCancel` of a nil parent, and a call of a nil `CancelFunc` (for `defer cancel()`, at the return).
  - An error is `nil`, `ctx.Err()`, `context.Canceled` or `context.DeadlineExceeded`, and can be used with `==`, `!=` and `errors.Is`.
    Another error is not accepted (`errors.New`, a type of the program with an `Error` method in a concurrent program that has values of the type `error`), and nor is `err.Error()` or a change of `context.Canceled` in the package, in a package that it imports, in another file of the module or in a package, also of another module, that a file of the module imports (issue #1365; go2lean rejects the program if it cannot read such a package, for example because its module is not downloaded).
    It follows the imports for each platform and build tag, and not only for those of the host (issue #1477), but not those of a file with `//go:build ignore`, which is in no package.
  - Not accepted: `WithTimeout` and `WithDeadline` (#710), `WithValue`, `WithoutCancel`, `WithCancelCause`, `Cause`, `AfterFunc`, `ctx.Value`, `ctx.Deadline`, a context type of the program, a function literal as a `CancelFunc`, and `go cancel()` (use `go func() { cancel() }()`). A context in a `//lean:always` condition can only be compared with another context.
- **Local HTTP servers** (#928). In a concurrent function, use `mux := http.NewServeMux()`, optional `mux.HandleFunc` registrations, and `s := &http.Server{Handler: mux}` in that order in the top-level block.
  Patterns are constant literal path segments, optionally ending in one named wildcard, or `"/"`.
  Handler arguments are literals. `Addr` and an inline `BaseContext` that returns an unchanged local context are optional.
  Call `s.ListenAndServe()` once in that block.
  Call `s.Shutdown(ctx)` at most once there or in a direct `go func() { … }()`.
  The mux and server can only be used in these operations and in direct reads of the server’s `Addr` field.
  The initial address is evaluated once, and an omitted field reads as the empty string.
  - An already shut down server returns `http.ErrServerClosed`.
    Otherwise listen can fail, wait for shutdown, or run requests before it returns.
    Shutdown before listener registration succeeds even with a cancelled context.
    A registered server can return nil, return a listener error, or wait on active connections and return the context error.
    The model can report a deadlock while waiting for the network and cannot prove `//lean:terminates` for a system with a server.
  - Each handler uses its server-provided writer directly.
    It can set constant headers, write constant text with `w.Write` or `fmt.Fprintf`, call `http.Error` with a constant error status, flush with `w.(http.Flusher).Flush()`, in this form only (a flusher in a variable is an error), and serve a regular file with `http.ServeFile(w, r, "path")`.
    It can write an embedded file with `w.Write([]byte(page))`, for a variable `page` of the package that is a `string` with a `//go:embed` line, that is not exported, and that the package uses in no other way.
    It can test a file with `os.Stat("path")`, whose error can be nil or not each time.
    It can read a file: `f, err := os.Open("path")` for a regular file, `f.Close()`, also with `defer`, `_, err := f.Seek(…)` with constants, `s := bufio.NewScanner(f)`, `for s.Scan() { … }`, `x := s.Text()` and `err := s.Err()`.
    A path is a constant. The path of `os.Open` can also be memory that the handler captures, or a field of a node (see below), and must then name a regular file too. The lines and the errors are unknown.
    It can loop with `for { … }` (no condition), and use `break` and `continue` with no label.
    It can wait with `<-r.Context().Done()` and `<-time.After(d)` for a constant `d`, as a statement or as the cases of a `select`, also with a `default`; any case can run each time.
    `x := r.PathValue("name")` gives a text, as `s.Text()` does, that the handler can write, and that it cannot assign, test or use as a path.
    The writer of the server always has this method, and a flush has no effect in the model.
    A write can succeed or fail independently.
    Its count must be discarded, and so must the first result of `os.Stat` and of `Seek`.
    The error can be put in a variable that the handler declares, also in one that it declared before (`_, err = …`), and tested against nil, also in `if err := …; err != nil`.
    Its message can be passed to `http.Error` under a non-nil guard, until the variable is assigned again.
    The model has the reads of shared memory of a handler, and no other step of it: all else has an effect on the response only.
    A proof cannot inspect the wire response, request fields or route selection.
    A handler can also read memory that it captures: `x := e`, where `e` is a variable of the function around it or a field of a captured struct, and its type is `string`, `bool` or an integer type with no name.
    It can do so between `mu.Lock()` and `mu.Unlock()` (or `RLock` and `RUnlock`) of a captured lock, with only such reads in between.
    A string is then a text as above, and a number or a boolean can only be an argument of `fmt.Fprintf`. The values are unknown.
    It can find a node with `n := m[k]` or `n, ok := m[k]`, for a captured map `m` of pointers to structs and a key `k` that is a constant, or a text or a number that the handler has.
    It can test `ok` or `!ok`, and read the fields of `n` like those of a captured struct, also between the `Lock` and the `Unlock` of a lock of `n`.
    A section of another lock can find a node, but cannot read its fields: with no node, Go would panic there, and the lock would stay locked.
    It can have a stream of events: a channel that the handler makes (`stream := make(chan T, 100)`) and puts in a map `streams := &sync.Map{}` of the function around it, with `streams.Store(id, stream)`.
    `streams.Delete(id)` takes it out, also in a `defer`.
    A key is a constant, a text or a number of the handler, such as `id := rand.Int()`.
    `T` is a pointer to a struct, or a string, a boolean or an integer type with no name.
    The program sends an event to each request in this form only: `streams.Range(func(key, value any) bool { select { case value.(chan T) <- e: default: }; return true })`, where `e` has no call and no receive.
    The handler takes an event with `e := <-stream`, as a statement or as a case of a `select`, and reads the fields of `e` like those of a node.
    Before that it can send itself the nodes of a captured map, with `for _, n := range m { stream <- n }`.
    An event can get lost, as in Go, and the program cannot see that.
    So a proof cannot say that a request gets an event.
    A write to a node that comes after its event is a race with a read of a request.
    Another use of the map or of the channel is an error, such as `Load`, `close` or a second name.
    The model does not order a read of other captured memory after the event: a write of it before the send is reported as a race, where Go has none.
    It can use `b, err := json.Marshal(x)`, where `x` is a node, or a captured struct or a pointer to one.
    The bytes `b` can only be written, with `w.Write(b)` or `fmt.Fprintf`, and the error is unknown.
    The model reads each field that JSON can have, and the nodes in the maps of `x`.
    `x` can have a method `func (n *T) MarshalJSON() ([]byte, error) { type alias T; n.mu.RLock(); defer n.mu.RUnlock(); return json.Marshal((*alias)(n)) }` in this form only, for a `sync.RWMutex` or a `sync.Mutex` (with `Lock` and `Unlock`) of the node, and the reads have this lock.
    The fields of JSON are strings, booleans, integers, structs, slices, arrays and maps of these, and maps of nodes.
    A field of a node can also be another pointer: it is always nil, as each statement that gives it a value is an error.
    The type of a field, also one of another package of the module, can have a method `MarshalJSON` of the value (`func (p Ports) MarshalJSON()`) that only computes with its copy.
    Such a method has assignments to local variables, `if`, `range` with `:=` over a slice, an array, a map or a string, `return`, calls of functions and methods of its package that are the same, `json.Marshal` of a type with no such method, functions that build text (`fmt.Sprintf` with strings, numbers and booleans, `strings.Join`), and `x = append(x, …)` for a local `var x T`.
    It has no value of a type with a method `Error`, as the handler can call this method of the error that it gets.
    A node that locks in its `MarshalJSON` cannot have a map of nodes that lock too: two requests that each wait for a second lock can be in one deadlock with the program (issue #1772).
    A method `MarshalJSON` has exactly the signature of `json.Marshaler`: `encoding/json` ignores another one.
    Another method that `encoding/json` can call (`MarshalText`, `IsZero`), an embedded field and an interface are errors.
    A write that can happen at the same time is a race, from the registration of the server to the end of the program: also after `ListenAndServe` or `Shutdown` has returned, where Go can have no request left.
    Other captures, calls outside this subset, escaping the writer or its header, and registration on the default mux are errors.
  - The listener and server use the standard resolver, logger and response values.
    Programs that can install callbacks through `net.DefaultResolver`, `log.Default`, `log.SetOutput`, `slog.SetDefault`, or replacements for the supported response error variables, `io.Discard` and `crypto/rand.Reader` (which `http.ServeFile` reads) are rejected. go2lean looks for them in the files of the module, and in the packages of other modules that a package of the module imports together with this one, directly or not (issue #1477).
    **What you must trust:** that no other package of the program uses them, for example one that only a `main` in another module imports.
    Setup outside the system can call `log.SetOutput(os.Stdout)` or `log.SetOutput(os.Stderr)` directly.
    The translator rejects direct changes to those variables or their files.
    The model assumes the standard streams stay valid and that code does not change the files through an alias.
    Assigning or taking the address of `http.ErrServerClosed` is also an error.
    For other system-level setup the same trust assumptions apply as elsewhere in the standard library model.
- A local `f := func() { … }` can be called by `f()` in the function or literal that declares it.
  Calling it from another literal can fail even in the same goroutine.
  Every use must be a direct call statement, with no arguments or results.
  Each call uses the current values of captured variables and the same cells for shared memory.
  A return ends just that call.
  Reassigning the closure, giving it another name, passing it as an argument, starting it with `go` or deferring it is an error.
- `go func() { … }()` starts a function literal. The literal can use the variables of the function around it. A variable that no code assigns after its declaration is given to the literal as a value, so it costs no state; a loop variable is one of these (Go 1.22 makes a new one for each iteration).
- **Integers** wrap at the size of their type (`int` and `uint` have 64 bits), as in Go. The operators are `+`, `-` and `*`, and the comparisons. The arithmetic of a `//lean:always` condition is exact, and does not wrap.
- **Assignments.** `_ = e` computes `e`: `_ = <-ch` waits, and `_ = x` is a read of `x`.
  `i, xs[i] = 1, 2` uses the `i` of before the assignment, also with a call, a receive or a map lookup on the right side (`i, xs[i] = f()`), for an `i` that no other goroutine and no pointer can reach: for a shared one, see the order of evaluation below.
  An assignment that replaces a slice or a map and then writes a part of it (`xs, xs[0] = ys, 1`, where Go writes the old slice) is an error, and so is a case of a `select` with a part of a variable as its second target (`case i, xs[i] = <-ch:`), or with an index or a pointer from shared memory.
  A `range` computes its value once: a body that changes the loop variable, or the variable of the channel, changes no iteration.
  `range` over a string, `range` over a slice that the loop changes (also `delete(m, k)` in a `range` over `m[k]`), and a loop variable that is a struct with a lock in it or a shared one are errors.
  `+=` is for integers only, and not for strings.
- **Order of evaluation.** Go orders the calls, the receives and the atomic operations of a statement, and not the reads of variables between them, and its compiler often reads last.
  So a statement that reads shared memory and also has one of these is an error (issue #1080):
  `c.xs[c.i] = f()`, `c.xs[0] = <-ch`, `y, z := c.i, f()`, `n += hits.Load()` for a shared `n`, and `if c.n == hits.Load()`.
  Give one of them to a variable first: `v := f()`, and then `c.xs[c.i] = v`.
  Go has an order in two cases, and they are accepted: an operand of its own call, receive or atomic operation (`c.n = f(c.n)`, `hits.Add(c.d)`, `<-c.ch`), and the left side of `&&` and `||` (`c.ready && hits.Load() > 0`).
  A write is after the call, so `c.n = f()` is accepted.
  The same is true of an index or a slice expression that can be out of range, next to one of these that changes something or can wait:
  `xs[i] + hits.Add(1)`, `f(xs[i], hits.Add(1))` and `x, y := xs[i], <-ch` are errors, because Go can do the `Add` and then panic (issue #1225).
  This is by form: an index that is in range (`xs[0] + hits.Add(1)`) is an error too.
  `xs[i] + hits.Load()`, `hits.Add(xs[i])`, `xs[hits.Add(1)]` and `xs[i] = hits.Add(1)` are accepted.
- **Concurrent package logging.** `log.Print`, `log.Println` and `log.Printf` compute their arguments as statements.
  They take `nil`, constants without methods, and modeled integers, booleans, strings and errors.
  A formatting method of the program or `args...` is an error.
  The environment check for local HTTP servers applies even in a system without a server.
  It rules out user-defined writers under the same standard stream assumptions.
  The model omits the text and assumes that writes to the standard streams return normally.
  It omits the logger’s internal mutex, so it can report a race that the logger orders in Go.
- **A `*log.Logger` in a concurrent program** (issue #928).
  `log.New(w, prefix, flags)` gives a logger for `w` that is `os.Stdout`, `os.Stderr` or `io.Discard`, written so in the call.
  Another writer is an error: its `Write` can wait or change shared memory, and the model would not have that.
  A logger can be a variable, a parameter, a result, a field, an element of a slice or a map, and a value of a channel.
  `==` is exact: each `log.New` gives another logger.
  `l.Print`, `l.Printf` and `l.Println` are statements with the rules of `log.Print` above.
  They panic if `l` is nil, after Go computes the arguments.
  Go can read `t.l` in `t.l.Print(t.set())` before or after the call, so this is an error if `t.l` is shared memory: give one of them to a variable first.
  Errors: the other methods, a method value, `go l.Print(x)`, `defer l.Print(x)`, a `log.Logger` that is not behind a pointer, `&log.Logger{}`, and a logger in `//lean:always`.
- **Waits for a time in a concurrent program** (issue #710): `time.Sleep(d)`, also in a `defer`, and `<-time.After(d)` as statements, and `case <-time.After(d):` in a `select`.
  The model has no real time: each wait can end at any moment after it starts, also before a shorter one that started earlier.
  So the model has each schedule of Go, and more: a proof covers each duration, and go2lean can report a panic or a race that the durations make unlikely in Go.
  A wait gives no order: `x = 1` in a goroutine and a read of `x` after a `time.Sleep` is a data race, as in Go.
  A wait ends, so a program in which a goroutine waits for a time is not in a deadlock.
  go2lean computes `d` as Go does, with its panics and its reads of shared memory, and the model does not use the value.
  Errors: `time.After` in a `select` with a `default` (the model does not know if the time is over), the channel of `time.After` in a variable or in another expression, the value that it gives, `go time.Sleep(d)`, `time.NewTimer`, `time.NewTicker` and `time.Tick`.
- **`os.Stat` and `os.Lstat` in a concurrent program** (issue #928): `info, err := os.Stat(path)`, `info == nil` and `info.IsDir()`.
  The model has no disk: each call gives an error, a file or a directory, also for two calls with one path.
  So a proof holds for each state of the disk, and a search can report a panic that your disk does not give.
  One value of `info` has one answer for `IsDir`, and `IsDir` of a nil `info` panics.
  The error is not nil, and each other comparison with it takes each of the two answers, as for an error that the program builds.
  go2lean trusts that the call returns.
  Errors: `==` of two `fs.FileInfo`, the other methods (`Size`, `ModTime`), a print of an `fs.FileInfo`, a type of the program with the methods of `fs.FileInfo`, and `os.Stat(path)` as a statement with no result.
- **A method with a value receiver in a concurrent program** (issue #928): `p.Get()` for a struct, or for a named integer, boolean, string, array, slice or map.
  Go copies the receiver before the call, so the call reads each field, also one that the method does not use, and each read can be a data race.
  A field of a type that the model does not have is permitted if the program does not use it.
  A receiver with a slice or a map in it has the rules of an argument: it is a variable of the caller that is not shared, and the method does not change it.
  Errors: a struct with a lock or an atomic value in it (Go copies the lock), a method of an embedded field, a pointer to a type that is not a struct, `p.Get` as a value, `T.Get(p)`, and `defer p.Get()`.
- **The functions of the other packages of the module in a concurrent program** (issue #928): a call, `go lib.F()` and a method of a type of another package, as for the functions of the package.
  The model has the instructions of the function itself, also if it has a contract or is `//lean:trusted`: a contract does not replace its body here.
  A function that reads or writes a package-level variable is an error, and so are a function of another module, and an HTTP server or a handler in a function of another package.
  A message and a position of `explore` name such a file with its directory (`lib/lib.go:12`).
  `run-diff` changes the timing of the statements only in the files of the package.
  In a package with a `//lean:system` function, go2lean also sees the types that the other packages do not export.
  So it can refuse a print of an error in the sequential code of such a package that it accepts in a package with no concurrent program: put the program in a package of its own.
- **The timers of `time.AfterFunc` in a concurrent program** (issue #710): `t := time.AfterFunc(d, func() { … })`, and `t.Stop()` and `t.Reset(d)` as statements, also `defer t.Stop()`.
  As for a `time.Sleep`, there is no real time: a timer that is set can fire at any moment, and then the function runs in a goroutine of its own.
  `Stop` does not wait for a function that has started, and after a `Reset` two runs of the function can overlap, as in Go.
  So a variable that the function writes needs a lock, a channel or an atomic value, also after a `Stop`.
  A `*time.Timer` can be a variable, a parameter, a result, a field, an element of a slice or a map, and a value of a channel.
  `==` is exact, and a call of `Stop` or `Reset` of a nil timer panics.
  The result of `Stop` and of `Reset` is an error: it can show what another goroutine did, and Go gives no order for that, so the program can have a data race that the model does not show.
  A program that makes a timer, or calls `Reset`, again and again has no finite number of states.
  Other errors: a function that is not a function literal (write `func() { f() }`), a timer that `time.AfterFunc` did not make, its `C`, `go t.Stop()`, `t.Stop` as a value, an embedded timer, and a timer in `//lean:always`.
- Shared memory. A variable that two goroutines can reach is a cell of the state, and each read and each write of it is a step. See `examples/shared` and `examples/twophase`. The variables that are cells:
  - an integer or a boolean with `&x` in the program, used through the pointer (`*p = v`, `*p += 1`, `v := *p`), also as an argument (`go add(&n, &mu)`);
  - an integer or a boolean that a function literal uses, if the program assigns it after its declaration;
  - each field of a struct that is an integer, a boolean, a channel or a pointer to an integer (`c.n++`, `&c.n`).
    A field can also be a `sync.Mutex`, a `sync.RWMutex`, a `sync.WaitGroup`, an atomic value or another struct.
    A struct is made with `var c T`, `T{…}`, `&T{…}` or `new(T)`, and is passed as a pointer, including `f(&T{…})` and `go f(&T{…})`.
    The literal has the same ownership rules as in `p := &T{…}`.
  - an `atomic.Int32`, `atomic.Int64` or `atomic.Bool` (`Load`, `Store`, `Add`, `Swap`, `CompareAndSwap`), and an integer that the functions of `sync/atomic` use (`atomic.AddInt64(&n, 1)`, and the same for `Load`, `Store`, `Swap`, `CompareAndSwap`, with `Int32`).
- Values (see `examples/replog`). A value of a concurrent program is an integer, a boolean, a string, a struct, an array, a slice or a map with integer, boolean or string keys, and these in each other (`[3][]int`, `map[string][]int`, a slice of structs).
  A channel can carry any of them. A variable of another type, as `any` or `float64`, is an error (issue #1129).
  A named result starts with its zero value, also one with the name `_` (issue #1128).
  A named result that is a `*sync.Mutex`, a `*sync.RWMutex` or a `*sync.WaitGroup` is an error, also if the function assigns it before each return, since the model has no nil pointer to one: give the result no name.
  - A string is a number in the model: each string constant gets one, and `""` is 0. So `==` and `!=` are exact, and `<`, `len` and an index are errors. The generated file lists the numbers.
  - **Text that the program builds** (issue #1229):
    `s + t`, `fmt.Sprintf`, `Sprint` and `Sprintln`, `fmt.Errorf`, `errors.New`, `strings.Join`, `Replace`, `ReplaceAll`, `ToLower`, `ToUpper` and the `Trim` functions but `TrimFunc`, `strconv.Itoa`, `Quote` and `FormatBool`, and `Join`, `Base`, `Dir`, `Ext` and `Clean` of `path` and `path/filepath`.
    The model does not know the text. A built error is not nil, and each other comparison with a built text or error (`==`, `errors.Is`), and `strings.HasPrefix`, `HasSuffix`, `Contains` and `EqualFold`, takes each of the two answers.
    So a proof covers each text, and a search can report a panic that Go does not have (`if fmt.Sprint(1) != "1" { panic(…) }`).
    In a program with one of these, `==` of structs or arrays with strings in them and a comparison of strings in `//lean:always` are errors.
    A map with strings in its keys is also an error, except for a string key when only errors or the answers to string predicates are unknown.
    A string built as a direct argument of `fmt.Errorf` or `errors.New` can only contribute to the error, so `fmt.Errorf("cycle %s", strings.Join(cycle, " -> "))` allows a `map[string]int`.
    The check still looks inside that argument for other built strings, as in `fmt.Errorf("%s", strings.ToUpper(m[fmt.Sprint(n)]))`.
    Storing the built string in a variable first also keeps the restriction.
    `fmt.Print`, `Printf` and `Println` are statements that only compute their arguments, and a use of their results is an error.
    The argument of `panic` alone does not count as text that the program builds.
    When the program also builds text elsewhere, the check for string keys includes strings built in panic arguments.
    A deferred call of `fmt` or `strings.Join` with a map or slice argument, even inside a struct or array, is an error (issue #1880).
    Go copies the argument at the `defer` but can read its elements at return, after another goroutine starts.
    To read the elements now, compute the string before the `defer`.
    An argument of a function of `fmt` is an integer, a boolean, a string, an `error`, or an array, a slice, a map or a struct of these, with no methods.
    `run-diff` does not compare the variables with text in them.
  - **A map of pointers to structs** (`map[string]*node`, issue #928).
    A pointer in the map has the same fields and locks as the variable that it came from, so a write through one name is seen through the other, and a data race on a field is found through each name.
    The forms are `m[k] = p`, `m[k] = &T{…}`, `m[k] = nil`, `p := m[k]`, `p, ok := m[k]`, `m[k].f`, `m[k].f = v`, `m[k].mu.Lock()`, `m[k].method()`, `f(m[k])`, `for k, p := range m`, and `==` and `!=` of two pointers or a pointer and `nil`.
    A missing entry is a nil pointer. A use of it panics where Go panics, also at a `defer p.mu.Unlock()`.
    `T` must have a field that is an integer, a boolean, a string, a channel or an atomic value, also in a struct in it.
    The slices and the maps in the fields of a node are shared memory, so a `range` over `m[k].xs` needs `slices.Clone`.
    Errors: a pointer that can be nil in a statement with a receive or a call, where Go does not say which is first (`m[k].n.Add(<-ch)`); `*p` and a field through a pointer in `//lean:always`, in a program that reads such a map; and a pointer to a struct in a slice, a field or a result.
  - **A channel of pointers to structs** (`chan *node`, issue #928), for the same `T` as in a map.
    The pointer keeps its identity on the way: a write by the sender after the send, and a use by the receiver with no lock, are a data race.
    The forms are `ch <- p`, `ch <- &T{…}`, `ch <- nil`, `ch <- m[k]`, `p := <-ch`, `p, ok := <-ch`, `for p := range ch`, and the cases of a `select`.
    A receive from a closed channel gives a nil pointer, and a use of it panics where Go panics.
    A receive in another expression (`f(<-ch)`, `(<-ch).n`, `other <- <-ch`) is an error: give the pointer to a variable first.
  - A struct with no lock in it is a value:
    `q := p` copies it, `p == q` compares it (an error if it has a blank field), and it can be a parameter, a result and an element of a channel.
    A struct that has a `sync.Mutex`, a `sync.WaitGroup` or an atomic value, or whose address the program takes (`&c`, a method call, a function literal that uses it), has one cell for each field, as before; a field of it can be a string, an array, a slice or a map.
  - Slices: `append(s, v…)`, `len`, `s[i]`, `s[i] = v`, `s[a:b]`, `make([]T, n)` with a constant `n` (a capacity must be a constant, or `len(x)` for the length 0; a constant of more than 65536 is an error, also for a channel), a literal, `nil`, `slices.Clone` and `for i, v := range s`.
    A local slice can be compared with `nil` by `==` or `!=` when all its assignments show that an empty value is nil, or all show that it is never nil.
    For example, a function returning only `nil` or a nonempty literal gives the first case, and `s := make([]int, 0)` gives the second.
    The comparison still reads a shared variable even when the answer is constant.
    A field, a slice parameter or a local that can be both nil and allocated empty has no such comparison.
    Maps: `m[k]`, `v, ok := m[k]`, `m[k] = v`, `delete`, `len`, `make`, a literal, `m == nil`, `maps.Clone` and `for k, v := range m`.
    The model of a `range` over a map takes the entries in each order that Go can take, so the number of states grows fast with the entries (three are cheap).
    The body can `delete` from the map, or assign `m[k]` for the key `k` of the loop, and not both; any other change of the map in the body is an error, since Go can give a new entry to the loop or not.
    Arrays: the same as slices, with no `append`.
  - Panics, as in Go: an index that the slice does not have, and a write to a nil map. `s[a:b]` panics if `b` is more than `len(s)`: the model has no capacity, so Go code that takes a part past the length and inside the capacity (`s = s[:0]` and then `s[:2]`) panics in the model and not in Go. `cap` of a slice is an error.
  - A slice or a map has one owner. In Go two variables can name the same elements, and in the model each variable has its own value, so the translator rejects each statement that would give a second name:
    `b := a`, `b := a[1:]`, `b := append(a, v)`, a struct or a literal that takes `a`, and `ch <- a`.
    Write `slices.Clone(a)` or `maps.Clone(a)`, which copy in Go too.
    A clone of elements with a slice or a map in them is an error (Go copies only the outer slice or map), and so is a `delete` from a map in an entry of a map.
    `a = append(a, v)` and `a = a[1:]` are accepted, with the same variable on both sides.
    The two sides must have the same variables, not only the same text:
    `xs := append(xs, v)` in an inner block is an error.
    Any other `append` to a slice with a name is an error, also in an expression (`len(append(a[:1], v))`):
    Go can write `v` in the elements of `a` (issue #1233).
    A place with a call in it is not the same place twice:
    `s[n.Add(1)] = s[n.Add(1)][:1]`, with an `atomic.Int64` `n`, is an error (issue #1123).
    A new value has no other name: a literal, `make`, `nil`, a `Clone`, a receive and the result of a call.
  - A parameter that is a slice or a map is for reading only: a change of it is an error, and so is its return.
    A function literal can use a parameter that is a slice, a map, or a struct with one in it, if the program starts the function only with `go`, and never with a plain call: a caller of a plain call can still change the elements.
    A function literal can use a struct parameter with no slice and no map in it in each function, if nothing changes the parameter.
    A function returns a variable of its own, or a new value.
    A return of one variable in two results (`return xs, xs`, `return m, m[1]`), or of a variable that a goroutine got (`go f(xs)`, or a function literal that uses it), is an error (issues #1081 and #1082).
    The argument is a variable of the caller that is not shared, or a new value.
  - A slice or a map that two goroutines use is one cell: a variable that a function literal uses and the program changes (also `s[i] = v`), or a field of a shared struct.
    Each use of it is a read or a write of the whole cell, so a write of `s[0]` and a read of `s[1]` with no lock are a data race in the model, and not in Go.
    The proof is for less than Go permits here, and never for more.
    In `for k := range g.Nodes`, a direct field of a variable can be a shared map of pointers to structs.
    The loop reads the map once, tries every key order and does not read the structs behind the pointers.
    The translator rejects a value variable or a possible change of the map, including an assignment to a field or entry of the same underlying map type or a deletion anywhere in the system.
    A write through a pointer in the map still uses the shared cells of the struct.
    In `for i, v := range d.Parents[k]`, a shared map field can hold the slice if `d` is a variable and `k` is a variable, a constant or a direct field of a variable.
    In `range d.Children[node.Name]`, the loop reads `node.Name` once, even if the body writes to it.
    The loop keeps the original field address, key and length, and reads each element when its iteration starts.
    An index alone needs no element read.
    A write to `d.Parents[k][i]` keeps the slice in place.
    The translator rejects a possible replacement, even a write to another entry, a deletion or an assignment to a field of the same map type elsewhere in the system.
    In `for _, source := range node.Task.Watch`, the loop saves the address and length of the shared slice field and reads each element at the start of its iteration.
    After expanding embedded fields, each selection must be a direct field, with a variable at the root and no pointer between fields.
    The translator rejects an assignment to a field of the same underlying slice type or a write through a field or pointer of a struct that contains a slice or map.
    For other shared slices in a range, or a shared slice as an argument, copy it with `slices.Clone` under the lock first.
  - A variable that no code changes after its declaration is given to a function literal, and to `go f(xs)`, as a value: the goroutines only read it.
- A data race is a bad state, as a deadlock is: two goroutines are each at a read or a write of the same cell, at least one of the two is a write, and they are not both operations of `sync/atomic`.
  Each of the two can run next, so no lock and no channel puts one before the other.
  `S.safe` proves that no schedule has such a state, and `explore` prints the two goroutines and their Go positions.
  This is the rule of Go's race detector, for all schedules and not only the one that ran:
  `internal/explore/testdata/sharedmem` has 16 small programs, and the detector reports a race in the same ones.
  - `n++` on a cell is a read and then a write: two steps, so `S.safe` of a counter with a lock also proves that no update is lost, with a `panic` after the `Wait` that checks the count.
  - `a && b` and `a || b` read a cell in `b` only if `a` does not give the result, as in Go.
  - **The result of a receive from a buffered channel** (issue #1348).
    The value or the `ok` of a receive can show that another goroutine has received from the channel before, and Go does not order the two receives.
    So a race can be in Go and in no state of the model:
    `x = 1; <-ch` in a goroutine, and `if v := <-ch; v == 2 { r = x }` in main, with 1 and 2 in the buffer.
    A program is an error if two goroutines can receive from one channel with a capacity, one of them uses the value (or the `ok`, or a `range`, of a channel that the program closes), and the program has shared memory that could be in a race: two goroutines use it, at least one writes it, and not only with `sync/atomic`.
    An `Add` and a `Wait` of one `WaitGroup` in two goroutines count too.
    Two uses that a `go` statement orders do not count: a write before the `go`, and a use in the goroutine that it starts.
    The rule does not look at locks and at the order that channels and `Wait` give, so it also rejects correct programs, such as a pool of workers that `range` over a buffered channel and add to a sum under a mutex.
    Use a channel with no buffer, receive in one goroutine only, do not use the result, or share the memory with `sync/atomic` only.
    A pool with no such memory (`examples/pool`) is accepted.
    A variable, a parameter and a function literal keep the name of a channel; a channel from a field, a slice, a map or a result of a function counts as each channel with a capacity in the program.
    An exception is a field of a struct value, or an element of a slice with a constant index, that nothing changes after its literal: it keeps the name too.
  - **A send and a `close` of one channel** (issue #1378).
    Go's race detector reports the two if nothing orders them.
    The value or the `ok` of a receive from a buffered channel, and the `default` case of a `select`, can show that the send is over with no order in Go, and no state of the model has the two.
    So a program is an error if it has such a receive (the rule above), or a `default` case with a buffered channel in a case, and a send and a `close` of one channel in two goroutines that have no order that go2lean knows.
    It knows two orders. One is a `go` statement.
    The other is a `WaitGroup`: a `Wait` always runs before the `close`, and the goroutine of the send calls `Done` one time, after the send, and has an `Add` of its own in the statements just before its `go` statement (`wg.Add(1); go worker(…)`, or `wg.Add(2)` before two `go` statements), as in `examples/pool`.
    The rule also rejects correct programs with another order, such as a signal on a channel, an atomic countdown, `wg.Add(n)` before a loop, or a `Done` in a function that the goroutine calls (call it, or `defer` it, in the function of the `go` statement).
- **WaitGroup.** `Add`, `Done` and `Wait`.
  An `Add` with the counter at 0 must come before a `Wait`, or after the `Wait` has returned; if not, Go can panic with `WaitGroup is reused before previous Wait has returned` or `Add called concurrently with Wait`.
  So a state where a goroutine is at such an `Add` and another one is at a `Wait` of the same `WaitGroup` is a bad state, as a data race is (issue #933):
  `go func() { wg.Add(1); … }(); wg.Wait()` is an error of the program, and `wg.Add(1); go func() { … }(); wg.Wait()` is not.
  It is a bad state also if the counter was 0 while the goroutine was at its `Add` and another `Add` ran first (issue #952): in Go the first `Add` must be synchronized with each `Wait`, and the race detector reports it, also when Go cannot panic.
  Two goroutines can each call `Add` if the `Wait` comes after both, for example after a receive from each one.
  An `Add(0)` counts too if the counter is 0, because Go panics if it runs while the last `Done` releases the goroutines that wait; so the search can report an `Add(0)` next to a `Wait` that never waits, which Go accepts.
  A counter below 0 or past 2147483647 (it is an `int32` in Go) panics.
  This is stricter than Go for an `Add` that wraps to a valid counter:
  Go takes `wg.Add(1 << 32)` as `wg.Add(0)`, and the model panics (so `run-diff` reports a difference there).
  `wg.Go` is not in the subset. See `internal/explore/testdata/waitgroup`.
- **Copies of a lock.** A copy of a `sync.WaitGroup`, a `sync.Mutex` or a `sync.RWMutex` is another one in Go.
  A copy (`w := wg`, `w := *p`, `m := s.mu`), a parameter or a result that is not a pointer, and an assignment to one that exists (`mu = sync.Mutex{}`) are errors.
  `var wg sync.WaitGroup`, `sync.WaitGroup{}`, `&sync.WaitGroup{}` and `new(sync.WaitGroup)` make a new one; `new(wg)` of a variable (Go 1.26) is a copy, and an error.
  An assignment to a whole struct that has a lock in it or that the program shares (`s = S{}`) is an error too, because Go writes the fields that exist: assign them one by one.
- **`defer`** of `close`, `panic`, the methods of the locks and the atomic operations. The arguments and the receiver are the ones at the `defer`, and a `defer` in a branch runs only if the branch did. Errors: a `defer` in a loop (the model has no stack of deferred calls), `defer delete(m, k)`, and a deferred atomic operation on a field of a pointer that the function assigns again.
- **Reader/writer locks.** `sync.RWMutex` supports `Lock`, `Unlock`, `RLock` and `RUnlock`.
  A writer that reserves the lock waits for admitted readers, and new readers wait behind it.
  When the writer unlocks, the blocked readers are counted before their calls return.
  An invalid unlock is a failing state. Use a zero-value lock or a pointer to one, and do not copy a lock.
  `TryLock`, `TryRLock`, and `RLocker` are outside the subset.
  - A nil pointer is the address 0, and a read or a write through it panics.
- With `//lean:terminates` also in the doc comment, the stub `S.terminates` proves that every execution, in every schedule, ends with each goroutine at its end, and that no goroutine is before its end when the `//lean:system` function returns (`Conc.Terminates`).
  Its corollary `S.locksGranted` is a liveness property (`leads_to`): a goroutine that waits at a `Lock` gets the lock (`Conc.LeadsTo`, `Conc.lock_leadsTo`).
  See `examples/mutex`.

How the proofs work: compiled Lean code computes a certificate, which is the list of all the reachable states, with the successors and a layer for each state (`conc_cert%`).
The Lean kernel then checks the certificate (`Conc.checkCert`): the first state is the initial state, each successor is in the list, no state is deadlocked or panicked, and for termination each step goes to a lower layer.
`Conc.cert_safe` and `Conc.cert_terminates` prove that this check is sufficient.
The code that computes the certificate is not trusted: if it is wrong, the kernel check fails.

Limits: the number of reachable states must be finite and small (the mutex example has 250 states, and its proofs take about 3 seconds; two-phase commit has 662 states, and its three proofs take about half a minute; 2,000 states take about a minute and 7 GB of memory for each proof); of the package `context` only `WithCancel`, and no `time.After`; a function literal only in a `go` statement or a directly called local binding as above; no channel of channels or of structs with a lock in them, and no `var p *sync.WaitGroup`, `var p *sync.Mutex`, `var p *sync.RWMutex` or `var p *T` for a struct `T` with no value (a nil channel, `var ch chan int`, is in the model: a send or a receive on it waits forever, and a `close` of it panics).
For shared memory: a struct is not copied (`d := c`, a struct parameter, a value receiver) and is not a result of a function; a field is not a string, a slice, a map or a pointer to a struct; a loop variable is not shared (no `&i`, and no function literal that uses it if the body assigns it: copy it first); a channel, a pointer or a struct pointer that a function literal uses is not assigned after its declaration; a memory cell is never freed, so a loop that declares a shared variable in each pass must end; no variables of the package (issue #134); no `sync.Map`.
Liveness is proved only through termination: a program that runs forever (a server loop) cannot have `//lean:terminates`, and there are no fairness assumptions.

## Not yet

| Construct | Issue |
|---|---|
| Error types of other packages other than `*strconv.NumError`, `*exec.ExitError` and named strings of the program (such as `*os.PathError`), a `*T` as an `error` that is not `&T{…}`, `errors.As` with a target of an interface type, a target of `errors.Is` that is not a sentinel or a value of a string error type, error types with `Is`, `As` or `Unwrap() []error` methods | #40 |
| `ReadFrom` and `Cap` of a `bytes.Buffer`, a reader that has a name as an `io.Reader` (the state of an interface), and the `bytes` functions that are not in the first table | #60 |
| A float to `uint64`, `==` on a struct with a float, models that compute the results of `time.Parse` and `time.ParseDuration`, `time.LoadLocation`, `time.FixedZone`, time zones, `Time.String` on other receivers, `time.After`, `time.Timer` | #60 |
| The other tests of an error of `os` (`os.IsExist`, `os.IsPermission`, `os.IsTimeout`; `os.IsNotExist` of the error of a file), `os.Rename`, `os.Executable`, `os.ReadDir`, `os.Getpid`, `f.Seek`, `f.Stat`, `f.Name`, the rest of `bufio` (`Scanner.Buffer`, `Scanner.Split`, a Scanner of a file or of a named reader), the rest of `flag.FlagSet` (only a local `ContinueOnError` set can register flags and `Parse`), `flag.Var`, `flag.Usage`, `sync.OnceFunc`, `sync.OnceValue` | #139 |
| `os/exec` | #712 |
| `sort.Sort` of a `sort.Interface` that is not `T(x)` (an interface of another package), `sort.Float64Slice`, and a function value behind a pointer (`*func(int) int`) | #45 |
| For `//lean:heap` types (see "The heap"): a new node in the declared value of a package-level variable, a use of the heap in a function literal (other than a read in the literal of `sort.Search`) or a goroutine, marked types of other packages | #90, #134 |
| The uses of `recover` that "Recover" rejects | not in an issue yet |
| Embedded interfaces other than `error`, and embedded structs with methods or of another package | #357 |
| Interfaces of other packages, constraints other than `any`, `comparable` and `cmp.Ordered`, the other packages of the standard library | not in an issue yet |
| The other functions of `unicode` (such as `SimpleFold`), `math/bits` (`Div` and `Rem`) and `path` (`Match`) | not in an issue yet |
| Timers, `context.WithTimeout` and `context.WithDeadline` in a concurrent program | #710 |
| Liveness of programs that do not terminate (fairness, general `eventually` and `leads_to` contracts) | #714: step 6 of [design/tla.md](design/tla.md) |
| The recursion that "Recursion" rejects | #745 |
| `fallthrough`, and the labels that "Labels and goto" rejects | not in an issue yet |
| A `break` in a `switch` that has other code of the case after it | not in an issue yet |
| `range` over a function (`iter.Seq`, `iter.Seq2`) that is not a standard library iterator over a value or an iterator of the same package (see "Range over a function") | #45 (PLAN.md 8.54) |
| Package-level variables that a function changes and that a function with a mutex, an atomic, a channel or a goroutine uses; a variable that changes in a function literal; the forms that "Package-level variables that change" rejects | #134 |
| `s == nil` in a contract for a slice that is a parameter, a field or an element, the value of an assertion to an interface of another package | #135 |
| Generic named types and named types of pointers and channels, pointers, slices, maps and floats in an `any` and assertions to them, other assertions on an `error` to a nonempty interface than `c, ok := err.(I)` ("An error as an interface"), `any` or an interface of the package in a struct field | #135 |
| Errors with payloads other than structs and strings | not in an issue yet |
