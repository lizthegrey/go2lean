# go2lean

`go2lean` proves that your Go code does what you say it does, for every input. You write what a function must do in a comment above it. [Lean](https://lean-lang.org), a proof checker, checks that it's true.

## The problem

This function looks right:

```go
func Abs(x int64) int64 {
	if x < 0 {
		return -x
	}
	return x
}
```

It passes every test that most of us would write. It's also wrong. `Abs(-9223372036854775808)` returns `-9223372036854775808`, a negative number, because an `int64` has no room for the positive one.

A test checks the inputs that somebody thought of. A **proof** covers all of them: here, all 2^64. That matters more now that coding agents write Go faster than anyone can review it.

## How it works

Say what must be true, in a `//lean:` comment. We call this a **contract**. It's written in Go expressions, and the file stays ordinary Go:

```go
// Abs returns the absolute value of x.
//
//lean:ensures result >= 0
func Abs(x int64) int64 {
```

`go2lean check` translates the function into Lean (the translation is called the **model**), and Lean looks for a proof that the model keeps the contract:

```mermaid
graph LR
  A[Go code with contracts] -->|go2lean| B[Lean model]
  B --> C{Lean checks a proof}
  C -->|proved| D[proved for every input]
  C -->|not proved| E[the build fails]
```

This contract is false, so `check` fails:

```
mathx/mathx.go:6: Abs: the proof of its contract failed
```

`go2lean refute` takes an input that you suspect, runs it in Go and in Lean, and proves that it breaks the contract:

```
$ go tool go2lean refute ./mathx.Abs -9223372036854775808
Abs(-9223372036854775808)
  Lean: -9223372036854775808
  Go:   -9223372036854775808
  The contract of Abs is false for this input: Lean proved Abs.refuted : ¬ Abs.spec, by decide.
  Axioms of the proof: propext, Classical.choice, Quot.sound.
```

Now you decide. Change the code, or say that callers must not pass that value:

```go
//lean:requires x != -1 << 63
//lean:ensures result >= 0
```

`check` passes, and nobody wrote any Lean. The proof also shows that `Abs` never panics and always returns. The repository has [this example](examples/abs/abs.go), with a stronger contract.

Many proofs work like this one. When Lean can't find a proof by itself, you or your agent writes it: [docs/agents.md](docs/agents.md) has the workflow.

## Try it

You need Go 1.24 or later, and [elan](https://github.com/leanprover/elan), which installs Lean. In the root of your Go module:

```sh
go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest
go tool go2lean init        # make a Lake project next to go.mod
```

Lake is Lean's build tool. Put the `Abs` above in `mathx/mathx.go`, with `package mathx` at the top, and run:

```sh
go tool go2lean check ./...
```

The first run downloads Lean and builds the go2lean library. The whole example took a little over 2 minutes on a machine with 4 CPUs and a fast network, and can take much longer on yours. With v0.38.0, that first run also prints hundreds of lines of warnings from our own library. They are gone in the next release. Your result is at the end.

The [tutorial](docs/tutorial.md) goes on from here, to loops and concurrent programs. `go tool go2lean needs ./...` lists what your own code uses that go2lean can't translate yet.

Binaries for Linux and macOS are on the [releases](https://github.com/kitproj/go2lean/releases) page. A go2lean binary can't read code for a newer minor version of Go than the one it was built with. `go tool go2lean` always uses your module's Go, so it avoids this.

## What you can use it for

Put contracts where a bug is costly and the inputs are hard to list: parsers, validators, authorization checks, schedulers, concurrent code.

- **Panics and endless loops.** A proof shows that the function never divides by zero, indexes out of range, dereferences nil or fails a type assertion, and that every loop ends. You can take each promise back, with `//lean:may_panic` or `//lean:may_block`, and `check` lists the functions that need not return.
- **Concurrent programs.** For a `//lean:system` program, go2lean proves that there is no deadlock and no data race in any order that the goroutines can run, and that your `//lean:always` conditions hold.
- **Weak contracts.** A contract can say too little, and it proves as easily as a good one. `go2lean mutate` makes small changes to your code and lists the ones that your contracts don't catch.

go2lean has found real bugs in [Kit](https://github.com/kitproj/kit) this way.

## Use it as a guardrail

Add `go tool go2lean check ./...` to CI. A pull request that breaks a contract then fails.

An agent could also get a green build by changing the contract. To stop that, run `go tool go2lean lock ./...` once and commit `contracts.lock`. Without that file, `check` passes with a note. With it, `check` fails when somebody weakens or removes a contract. It accepts a stronger one if Lean proves that it's at least as strong.

Only a person should run `lock` again. Add a CODEOWNERS rule, `contracts.lock @your-team`, and require code owner review. [The contract lock](docs/agents.md#the-contract-lock) has the details.

## What you must trust

Lean checks each proof, and go2lean rejects `sorry`, Lean's way to skip one. But the proof is about the model. It's true for your Go code only if the model does what the Go code does. So you trust:

- **the translator**, which makes the model. We run Go and the model on the same inputs and compare the results, and that is a test, not a proof.
- **the models of the standard library**, most of them written by hand. Some give an unknown value, and a proof can't use it.
- **each function that you mark `//lean:trusted`**. go2lean takes its contract as true.

`check` lists the trusted functions, and the library models that the proofs rest on.

**We know of cases where the translation is wrong, and Lean can prove something false.** We fix these before anything else. The table below names most of them, and the [open issues](https://github.com/kitproj/go2lean/issues?q=is%3Aissue+is%3Aopen+Unsound+in%3Atitle) have them all. [docs/trust.md](docs/trust.md) says what else a proof does not cover.

## Where the project is going

- **MVP: useful on popular Go libraries.** That means 20 projects: 19 popular libraries with proved headline theorems, and [Kit](https://github.com/kitproj/kit), which isn't done. The libraries below are in the 19, and we have 11 of 20: `golang-lru` doesn't count yet. Its cache with a lock has a theorem now, with a condition on the lock, and whether that is enough is open ([#1935](https://github.com/kitproj/go2lean/issues/1935)). If a theorem about Kit's concurrency is too large for Lean to check, a complete search with `go2lean explore` counts for Kit instead. We will say next to the claim what we searched, and that it isn't a Lean theorem. Kit's HTTP server has [such a search](corpus/kit/README.md) now, for one small driver; Kit isn't done.
- **GA: the rest.** Nine more libraries, no known case where a proof can be false, and each area of the [progress table](#what-it-supports-and-what-is-left) at its target.

Neither has a date. [Issue #255](https://github.com/kitproj/go2lean/issues/255) has both bars and the numbers of today, and the [progress page](https://kitproj.github.io/go2lean/progress.html) has an estimate for each night.

## Libraries with proofs

These are popular Go libraries, at a pinned version, with their code unchanged. Each has two headline theorems. **This does not mean that the whole library is proved.** The page of each one says what its proofs leave out.

| Library | What is proved |
|---|---|
| [`google/uuid`](corpus/google-uuid/README.md) v1.6.0 | `Parse` never panics, and gives back each UUID that `String` writes |
| [`blang/semver`](corpus/blang-semver/README.md) v4.0.0 | `Parse` never panics. `Compare` is a total order that ignores the build metadata |
| [`Masterminds/semver`](corpus/masterminds-semver/README.md) v3.5.0 | `NewVersion` never panics, with the default settings of the package. `Compare` is a total order on versions with a valid prerelease, and ignores the metadata |
| [`dustin/go-humanize`](corpus/go-humanize/README.md) v1.1.0 | `ParseBytes` never panics on a string of at most 2^60 bytes, and round-trips on whole units |
| [`cespare/xxhash`](corpus/cespare-xxhash/README.md) v2.3.0 | Only the Go code of the `purego` build, and not the assembly that amd64 and arm64 use by default: `Sum64` never panics, and is the XXH64 hash with seed 0 |
| [`joho/godotenv`](corpus/joho-godotenv/README.md) v1.5.1 | On an input of at most 2^60 bytes, `UnmarshalBytes` always ends, and panics only for a value of 2^63 bytes or more, which needs a `$` or a `\` in the input (the proof does not cover memory). A simple line `K=V` gives the map with only that key and value; nothing about the error |
| [`tidwall/gjson`](corpus/tidwall-gjson/README.md) v1.21.3 | On an input of at most 1 MB (2^20 bytes), `ValidBytes` never panics and always ends, and it is true exactly for the JSON texts of RFC 8259 (it does not check UTF-8, and the proof does not cover memory). Nothing about `Valid` or `Get` |
| [`hashicorp/go-version`](corpus/hashicorp-go-version/README.md) v1.9.0 | `Compare` never panics on two versions that are not nil (at most 2^56 segments, and 2^60 bytes of prerelease and of metadata). It is a total order on versions with the same number of segments and no prerelease, or one like `rc1` or `beta.2` (the parts after the first dot are numbers, with no leading zero, below 2^63). **It is not an order for all versions**, such as `1.0.0-a.b` ([#1644](https://github.com/kitproj/go2lean/issues/1644)). Nothing about `NewVersion` |
| [`iancoleman/strcase`](corpus/iancoleman-strcase/README.md) v0.3.0 | On a string of at most 2^39 bytes, `ToSnake` never panics and always ends. It changes only the case of ASCII letters, the separators (space, `_`, `-`, `.`) and the white space at the two ends. Nothing about where the `_` go, or about `ToCamel` |
| [`oklog/ulid`](corpus/oklog-ulid/README.md) v2.1.2 | `UnmarshalText` never panics and always ends, for an `id` that is not nil, and gives back each ULID that `String` writes. **Nothing about `Parse`**: it depends on an order of evaluation that the Go spec doesn't give. Nothing about the functions that make a ULID |
| [`pkg/errors`](corpus/pkg-errors/README.md) v0.9.1 | `Cause` never panics, always ends and gives the original error (the same type, fields and text; the proof does not say the same pointer), for an error with no `Cause` method and any number of `Wrap`, `WithMessage` and `WithStack` on it. The text of `Wrap` is the message, `: ` and the text of the error (a message of at most 2^61 bytes, a text of at most 2^62). Nothing about a `Cause` method of another package, or about what `%+v` prints |
| [`hashicorp/golang-lru`](corpus/golang-lru/README.md) v2.0.7 | Only the package `simplelru`, for one goroutine, a size from 1 to 2^62 - 1 (also in `Resize`) and a nil callback: no sequence of calls panics, the cache never has more entries than its size, and each call returns what an LRU cache returns. Nothing about `Purge`, or keys with a float or an interface |
| [`hashicorp/golang-lru`](corpus/golang-lru-cache/README.md) v2.0.7, the cache with a lock | `Cache` from `New(size)`, so with no callback, for a size from 1 to 2^62 - 1: in the order in which the calls of any number of goroutines get the lock, each one returns what an LRU cache returns, and none panics (`Contains` has a theorem of its own, for one call). **This assumes that each call finds under the lock what the call before it left**: in Go the mutex gives that, and we don't prove it. Nothing about `Purge`, `PeekOrAdd`, `Resize`, a cache with a callback, or keys with a float or an interface |

[corpus/README.md](corpus/README.md) says how to check them yourself.

## What it supports, and what is left

The bars show how far we are from the GA bar. They are rough estimates of how much everyday Go code in each area go2lean handles today, except the Standard library, Multi-package programs and Pointers and shared state bars, which are counts. Code that it can't translate yet can go behind a `//lean:trusted` contract. `go2lean needs ./...` lists what your own code uses, and [docs/subset.md](docs/subset.md) has the details.

| Area | Progress | Target for GA |
|---|---|---|
| [Core language](#core-language) | `█████████░` 90% | 90% |
| [Errors](#errors) | `█████████░` 90% | 90% |
| [Functions as values](#functions-as-values) | `████████░░` 80% | 85% |
| [Pointers and shared state](#pointers-and-shared-state) | `██░░░░░░░░` 22% | 44% |
| [Concurrency](#concurrency) | `████████░░` 85% | 85% |
| [Standard library](#standard-library) | `██████░░░░` [64.51%](cmd/stdinventory/USAGE.md) | 80% |
| [Multi-package programs](#multi-package-programs) | `█░░░░░░░░░` 16% | 80% |
| [Tooling](#tooling) | `████████░░` 80% | 85% |

Concurrent logging and local HTTP servers accept an unused logger installer in a dependency when the checker can rule out references to it. See the [scope of the installer check](docs/trust.md#known-limits-of-the-model).

To be good enough for most services and CLIs, the main gaps are shared pointers, packages of other modules, and `io` streams.

For the Standard library bar: in 25 popular modules, 3,957 of 6,133 calls to the standard library (64.51%) go to a function with a model that we count as supported. It's an upper bound, because the count misses most unsupported arguments. The [inventory](cmd/stdinventory/USAGE.md) says how we count and what we leave out, and the [stateful library audit](docs/stateful-models.md) lists the restrictions.

For the Multi-package programs bar: 13 of the same 25 modules have functions that use another package of their own module. There are 783, and 132 of them translate (16.8%, counted on 1 January 2027). 82 of the 132 are in one module, `gods`, and 45 are in `tablewriter`, where most are short functions that set a field. Another 173 don't translate, although everything that they name from the other package has a model. The modules have no `//lean:` lines, so a function with a loop that needs one counts as not translated. The count doesn't cover `refute` and `run-diff` across packages. Until 1 January 2027 this bar was an estimate of 45%, which no count of functions supports. The first count was 81 functions (10.3%), and nearly all of the others came when a struct with a field that has no model stopped being left out as a whole. The target is still 80%.

For the Pointers and shared state bar: 1,052 of the 4,578 functions with a pointer, a slice or a map are in the model (22.9%, in the same 25 modules, counted on 2 January 2027 with #2003). **This area is not done.** It still stops 2,695 of the 4,578, and for 2,565 of those something else is missing too.

- **What counts:** a function is in the model if go2lean has no error for it, its types, its variables and the functions that it calls. The count misses a function that is called only through an interface, and is a little too high for that.
- **The target for GA is 2,000 functions, which is 43.7% and 44% in the table.** We chose that number, and nothing measures it. It is about twice the count of today, and this area can't reach it alone. At 44%, more than half of these functions still have no model, so GA does not mean that go2lean handles any code with pointers.
- **Nothing may get lost.** At commit a6b0ce7 the count was 486, and we keep each of these functions, unless we refuse one on purpose to fix a wrong translation. That happened to one of them, `LruList.Back` of `golang-lru` ([#1810](https://github.com/kitproj/go2lean/issues/1810)).
- **What changed on 1 and 2 January 2027:** the bar was an estimate of 60%, and the goal was 80% of the functions that only this area can stop. That share reached 90% with most of the work still to do, because a function leaves it when something else stops it too. So the bar is now the count, and the share is no goal any more. The target went from 80% to 44% for the same reason: the two numbers don't count the same thing, and 80% of the old share was already reached. go2lean translates no less than before.

Nothing measures the other bars.

A function that translates, or a use that has a model, is not a proof. [CONTRIBUTING.md](CONTRIBUTING.md) names the scripts that count.

## Commands

```sh
go2lean check ./...                          # translate, then build and check the proofs
go2lean needs ./...                          # list library calls with no model and unsupported constructs
go2lean refute ./mypkg.F 0 '"a"' '[]int{1}'  # prove that F's contract is false for this input
go2lean mutate ./mypkg                       # change the code, and list the changes the contracts miss
go2lean run-diff ./mypkg                     # run Go and the Lean model on the same inputs
go2lean explore ./mypkg                      # search concurrent programs for a deadlock, a panic, a data race or a false //lean:always
go2lean gen ./mypkg                          # translate only; add a proof stub per new function
go2lean lock ./...                           # write contracts.lock
```

## Documentation

- [Tutorial](docs/tutorial.md): verify your first functions, step by step.
- [Contracts](docs/contracts.md): the `//lean:` comments and the expression language.
- [Supported Go](docs/subset.md): what translates, and the rules for shared memory.
- [Trust](docs/trust.md): what a proof means, and what you must trust.
- [Using go2lean with an agent](docs/agents.md): the workflow for adding contracts and fixing proofs. `init`, `help` and a failing `check` link to it.
- [Using the Lean library](docs/library.md) in another Lake project.
- [llms.txt](llms.txt): an index of these docs for coding agents, in the llms.txt format.
- [PLAN.md](PLAN.md): the design and the roadmap.

## How the project is built

Coding agents write most of go2lean, and other agents review each change. Every pull request that changes more than documents must pass the proofs and the tests before it lands. The work is split into goals and lanes, in [issue #1468](https://github.com/kitproj/go2lean/issues/1468). If you want to help with agents of your own, read [docs/running-agents.md](docs/running-agents.md). [CONTRIBUTING.md](CONTRIBUTING.md) has the layout and the build, and [SECURITY.md](SECURITY.md) says how to report a vulnerability.

## Licence

MIT. See [LICENSE](LICENSE).

## Each area in detail

What go2lean supports in each area of the [table](#what-it-supports-and-what-is-left), and what is left.

### Core language

Supported:

- integers, booleans, strings, structs (also an embedded one with no methods, and an embedded pointer), arrays, slices (with `clear`), maps

- `if`/`switch`/`for`/`range`

- a loop that counts (`for i := 0; i < len(x); i++`), also with another constant step or toward another variable (`i, j = i+1, j-1`), that divides (`v /= 10`, for a negative `v` too), or that scans (`for len(b) > 0 && b[0] == ' ' { b = b[1:] }`), needs no `//lean:decreases` ([the rules](docs/subset.md#loops))

- labels and `goto` ([the rules](docs/subset.md#labels-and-goto))

- methods, named types, generics, interfaces

- `any` with type switches, also with a float, a `time.Duration` or a slice of basic types in it

- a type switch on the type parameter of a generic struct ([the rules](docs/subset.md#type-switches-on-a-type-parameter))

- `defer`, `panic`

- a deferred function that calls `recover` ([the rules](docs/subset.md#recover))

- recursion with `//lean:decreases`, also into both children of a tree or into a slice of them (`length(t)`), on `//lean:heap` nodes and with package variables that change

- a function with no body (assembly) that is `//lean:trusted`, or that `//lean:trusted` functions call, also with a struct that holds slices (`//lean:same_pointers`, [the rules](docs/contracts.md))

- loops that need not end with `//lean:may_block` ([the rules](docs/subset.md#loops-that-need-not-end))

Still to do:

- a `//lean:may_block` function in a function literal, a `defer` or a `go` statement, behind an interface, or with recursion ([the rules](docs/subset.md#loops-that-need-not-end))

- recursion through a function value or an interface method, of generic functions with other type arguments, and in functions that read an input, unless they use the heap or package variables that change ([#745](https://github.com/kitproj/go2lean/issues/745))

- in a contract, `s == nil` for a slice that is a parameter, a field or an element (in the code it is an input, with [exceptions](docs/subset.md))

- `fallthrough` and a `break` in a `switch` with other code of the case after it ([the list](docs/subset.md#not-yet))

- embedded structs with methods, embedded interfaces other than `error`, and structs with no name ([#357](https://github.com/kitproj/go2lean/issues/357))

- `defer` of a function literal, of a function value, or of a method of an interface of the standard library other than `io.Writer` and `io.Reader`

- a nil channel, more types in `any`, and an `any` or an interface in a struct field ([#135](https://github.com/kitproj/go2lean/issues/135))

- a `//lean:trusted` function that gives an interface of the package or an `any` is an error ([why](docs/subset.md))

- a map with an interface key other than `any` (`map[error]V`) is an error, and the model of [`map[any]V`](docs/subset.md#maps) knows only plain keys, such as numbers and strings ([#340](https://github.com/kitproj/go2lean/issues/340))

- a struct with a blank field (`_ int`) is an error ([#341](https://github.com/kitproj/go2lean/issues/341))

- `slices.Equal`, `Contains`, `Index`, `Compact` and `maps.Equal` on elements with a pointer or an interface, and `slices.Clone`, `Concat`, `Repeat`, `Collect`, `SortedFunc`, `SortedStableFunc` and `maps.Clone` on elements with a slice, map, pointer or interface, are errors (the model has no pointer identity and copies deeply: [the rules](docs/subset.md))

- a loop over a map in a function literal, an `Error` method or a function that calls itself is an error, as its order is an input ([why](docs/subset.md#maps))

- slice capacity: a slice expression past the length, up to the capacity, has no proof (to return as Go does: [#412](https://github.com/kitproj/go2lean/issues/412))

- known cases where a proof can be false:

  - another package gives a float or an interface to a generic function whose type parameter is `comparable` or `cmp.Ordered` ([an assumption](docs/trust.md))

  - a `//lean:trusted` function that waits in the standard library, or through the data of another module, while another goroutine changes memory that its caller reads ([an assumption](docs/trust.md))

  - another package gives a function a value of its own type for an interface that the package of the function declares ([an assumption](docs/trust.md))

  - a `//lean:trusted` function that writes memory of its caller through a result of another package, when the variable for the result has another type than the result, a `return` converts the result, or `:=` or `var` defines an error ([#2011](https://github.com/kitproj/go2lean/issues/2011), [#2013](https://github.com/kitproj/go2lean/issues/2013))

### Errors

Supported:

- `error` values

- `fmt.Errorf` with `%w` (a malformed `%w` is rejected)

- `errors.Is`/`As`/`Join`/`Unwrap`

- local struct and named string error types, also with an embedded `error`, or with a field that points to a slice of `uintptr` that nothing writes (the stack of `pkg/errors`)

- `c, ok := err.(causer)` for an interface that an error type of the package implements ([the rules](docs/subset.md#any-and-type-assertions))

- `fmt.Sprintf(format, args...)`, with a text that a proof does not know, also if an argument has a [`Format` method](docs/subset.md#errors) of the package that ends and only writes its text

- constant errors of a named string type (`const ErrShort Error = "…"`), also of another package of the module

- a package-level error of `errors.New`, or of `fmt.Errorf` with constants

Still to do:

- the rest of [#40](https://github.com/kitproj/go2lean/issues/40), such as `errors.As` to a struct error type of another package

- `fmt` of an error, and `err.Error()`, if go2lean cannot tell that the `Error` methods that can run are pure and do not panic ([the rules](docs/subset.md#errors))

- known cases where a proof can be false:

  - an error so deep that a print of it, or `errors.Is`, overflows the stack of Go ([an assumption](docs/trust.md))

  - a function that gives the pointer in a package-level error variable as its result, when the caller writes through it ([#1962](https://github.com/kitproj/go2lean/issues/1962))

  - a function that writes through `reflect`, when it gets the pointer in a package-level error variable ([#2038](https://github.com/kitproj/go2lean/issues/2038))

### Functions as values

Supported:

- closures, with literals that change the variables around them if the function only calls them ([the rules](docs/subset.md))

- a literal that changes the variables around it as an argument of a function that only calls it (`t.Each(func(x int) { n += x })`), if the function is in the same package and not generic ([the rules](docs/subset.md))

- function values in structs, slices, arrays and maps

- method values

- a call with `nil` for a callback that the callee replaces by a method value with a pointer receiver (`if f != nil { f = c.drop }`) ([the rules](docs/subset.md))

- a function of another package of the program as a value (`treemap.NewWith(utils.IntComparator)`), if it is not variadic and not generic ([the rules](docs/subset.md))

- a call of a function parameter or field in a function that uses the heap or a package variable that changes, with an unknown result ([the rules](docs/subset.md))

- `f == nil` and `f != nil` (nil is `none`, and a call of it panics)

- `sort`/`slices` functions that take a function (with `MaxFunc`, `MinFunc`, `IsSortedFunc`, `EqualFunc`, `CompareFunc`, `CompactFunc`, `BinarySearchFunc`, `sort.SliceIsSorted`, `sort.Find`, `sort.Reverse`, `sort.IntSlice`, `sort.StringSlice`, `sort.IsSorted`, `maps.EqualFunc` and `maps.DeleteFunc`)

- `range` over an iterator that you write (`for x := range l.All()`), with `break`, `continue` and `return` in the loop, if it is in the same package and not generic ([the rules](docs/subset.md))

- `range` over `slices.All`, `slices.Backward`, `slices.Values`, `maps.All`, `maps.Keys`, `maps.Values`, `slices.Chunk` and `strings.Lines`, `SplitSeq`, `SplitAfterSeq`, `FieldsSeq`, `FieldsFuncSeq`

Still to do:

- a literal that changes a variable around it and is stored, returned or deferred, or passed to a function that is generic, in another package, or does more than call it ([the rules](docs/subset.md))

- a method value of a method with a pointer receiver (`f = c.drop`), other than for the calls with `nil` above ([the rules](docs/subset.md))

- what a function parameter or field gives in a function that uses the heap or a package variable that changes: after a call, its result and all of the state are unknown, so a proof cannot say that a search with a `less` function finds a key ([the rules](docs/subset.md)). A call that gives or gets memory, and a call in a function with no state (`slices.IndexFunc(xs, f)`), are errors

- for a caller outside the translated code, nothing checks that the function that it gives writes no memory and depends only on its arguments ([the condition](docs/trust.md)), and a method of an `error` or a library interface that such a caller gives can write a slice or a pointer that the function also got, keep the memory of its argument, or give it back in an error, without the model knowing it ([#1161](https://github.com/kitproj/go2lean/issues/1161))

- an operand that can panic to the left of a call that need not return, such as `s[0] + f()`, is an error in a function that can go on after a panic or has `//lean:may_panic`, because Go runs the call first ([the rules](docs/subset.md#recover))

- a sort with a less or cmp function (or a use of a function that sorts with one) is an error in a function with `//lean:on_panic` or a deferred `recover`, because the model does not know the slice after a panic in the sort ([the rules](docs/subset.md#function-values))

- `iter.Seq` as the type of a variable or a parameter, an iterator that is generic or in another package, and the rest of [#45](https://github.com/kitproj/go2lean/issues/45)

### Pointers and shared state

Supported:

- pointers with one owner (lists, trees), also with any number of children (`kids []*T`, `kids []T`, `kids *[]*T`)

- literals of pointers with the type left out (`[]*T{{k: 1}, {k: 2}}`)

- a second name for a pointer in a function that writes, if no write reaches memory whose other name is read later ([the rules](docs/subset.md#pointers)), a function that stores a parameter in another one (`c.in = in`), also a method with the name of an interface method if no interface can call it

- a function that writes a pointer parameter and gives it back in a new struct (`v := new(T); v.f = p; *v.f = x; return v`)

- the address of a variable that nothing uses again (`o.level = &l`, `&Stamp{at: &at}`)

- the address of a place of a parameter as a result, also in a new value (`return &Part{parent: b, conf: &b.conf}`)

- the address of a `strings.Builder` or a `bytes.Buffer` given to a function that writes it (`add(&out, s)`)

- an append to a new slice anywhere in an expression, if the elements hold no memory (`return append([]string{n}, s...)`)

- a delete or an insert in a slice whose elements hold memory (`copy(s[i:], s[i+1:]); s[len(s)-1] = nil`, `copy(s[i+1:], s[i:]); s[i] = x`)

- a range over a part of a slice in a function that writes another slice (`for _, x := range s[1:] { out = append(out, x) }`)

- calls that write owned arguments in an expression, also in the condition of a loop (`for it.Next() { … }`) and beside `&&` and `||`, and in a function that uses the heap ([the rules](docs/subset.md))

- a slice that a struct keeps and only reads (`//lean:reads` on the field, [the rules](docs/subset.md#a-field-that-is-only-read))

- returning a full slice of an owned array and copying into one, or into a part of one, behind an owned pointer

- all of an array behind an owned pointer as an argument (`f(x, p[:])`) and a part of it for a call that only reads

- returning `append((*p)[i:], v)` for a slice that the caller gets back

- maps of slices and maps of maps

- heap for `//lean:heap` types with frames and `old()`, and a default proof for small functions whose nodes can be one node

- a default proof for the elements of a slice literal and of a table (`days[m-1]`, for `var days = [...]int{31, 28, …}`) with up to 64 elements

- two or more calls that write in one assignment or `return` (`x, y := g.Add(a), g.Add(b)`, [the rules](docs/subset.md))

- an assignment of two or more values to `//lean:heap` nodes (`e.prev.next, e.next.prev = e.next, e.prev`, [the rules](docs/subset.md))

- trees and graphs of `//lean:heap` nodes (`kids []*T`, `edges []edge`, two types that point to each other), also with the kids split, joined, inserted and deleted as in a B-tree

- generic `//lean:heap` nodes (`node[T]`), also from functions with a concrete type (`List[int]`) if the type holds no memory

- a `//lean:heap` node in a node, as the `root` of a linked list, if the code only uses its address and its fields ([the rules](docs/subset.md#a-node-in-a-node))

- an `any` in a `//lean:heap` node (`value any`), if the program puts no memory in an `any` ([the rules](docs/subset.md#an-any-in-a-node))

- package variables that change (including an `io.Reader` assigned from `crypto/rand.Reader` or a reader variable, with `//lean:may_panic` on functions that read it)

- direct sequential calls that carry state across packages of the same module and pass only values

- `run-diff` and `refute` with pointer inputs (aliases, nil, shared tails, owned slices of pointers; no cycles)

Still to do:

- maps of pointers, a map of slices or maps in a package variable that a function changes, and a write through the pointer that a `range` gives ([#357](https://github.com/kitproj/go2lean/issues/357))

- heap in closures (other than a read in the literal of `sort.Search`)

- pointer keys outside the heap, heap in goroutines, inputs with a cycle, an array or a map of pointers, or a slice that nodes share

- direct access to another package’s variables, a generic function or a `defer` in a call that uses the state of another package, an array of a package written through `a[:]`, `copy`, and a mutex ([#90](https://github.com/kitproj/go2lean/issues/90), [#134](https://github.com/kitproj/go2lean/issues/134))

- two names for one memory that go2lean still accepts, where a proof can be false:

  - a string or a node that another package gives the checked one through a variable of a third package ([#1775](https://github.com/kitproj/go2lean/issues/1775))

  - a part of an array in a package-level variable or in a node (`table[4:]`), when a function that you call then writes the array ([#1977](https://github.com/kitproj/go2lean/issues/1977))

- a read and a write of the same field of the heap in one expression (an error: Go does not fix the order)

### Concurrency

Supported:

- direct calls of a local closure (`f := func() { … }`, then `f()`) with shared captures

- goroutines, `go func() { … }()`, channels, `select`, `switch`, calls of functions and methods, also in an expression

- `WaitGroup`, `Mutex`, `RWMutex`, `context.WithCancel`

- shared memory: pointers to integers, structs with locks, variables that a function literal changes, `sync/atomic`

- values: strings, structs, arrays, slices and maps, with one owner each

- a local slice compared with `nil` when the program shows whether an empty value is nil

- maps of pointers to structs, with the identity and the nil of each pointer

- `range` over a shared slice field such as `node.Task.Watch` when no assignment can replace the slice

- `range` over a slice in a shared map field (`d.Parents[k]` or `d.Children[node.Name]`) when the map and its entries stay in place, with an element read on each value iteration

- `range` over a map, in each order

- key-only `range` over a shared map field of pointers to structs when the map stays unchanged

- strings and errors that the program builds (`fmt.Sprintf`, `fmt.Errorf`, `s + t`), as unknown ones

- string keys in maps when only errors or the answers to string predicates are unknown, including a string built directly for `fmt.Errorf` or `errors.New`

- deadlock freedom, no data race, termination and `//lean:always` invariants (with `forall`) over all interleavings

- `panic` as an assertion

- integers that wrap as in Go

- `time.Sleep`, and `<-time.After(d)` also in a `select` with no `default`, where each wait can end at any time ([the rules](docs/subset.md#concurrency))

- timers of `time.AfterFunc` with a function literal, and `Stop` and `Reset` as statements: a timer that is set can fire at any time ([the rules](docs/subset.md#concurrency))

- a `*log.Logger` from `log.New` for `os.Stdout`, `os.Stderr` or `io.Discard`, with `Print`, `Printf` and `Println` ([the rules](docs/subset.md#concurrency))

- `os.Stat` and `os.Lstat` in a concurrent program, with `IsDir`: a proof holds for each state of the disk ([the rules](docs/subset.md#concurrency))

- methods with a value receiver in a concurrent program: a copy reads each field, as in Go ([the rules](docs/subset.md#concurrency))

- calls of the functions and the methods of the other packages of the module in a concurrent program ([the rules](docs/subset.md#concurrency))

- a [local HTTP server with a read-only address and handlers that respond, only read shared memory (also with `json.Marshal`) and take a stream of events](docs/subset.md#concurrency)

- a test that samples schedules in Go and compares them with the model (`run-diff`; it does not compare a model with a data race, nor the fields of a shared struct)

Still to do:

- in a concurrent program:

  - pointers to structs in a slice, a field or a result ([#928](https://github.com/kitproj/go2lean/issues/928))

  - the results of `Stop` and `Reset` of a timer, `time.NewTimer`, `time.NewTicker` and `context.WithTimeout` ([#710](https://github.com/kitproj/go2lean/issues/710))

  - the other functions of `context` (`WithValue`, `Cause`) and general error values beyond `context` and the checked HTTP lifecycle

  - a deferred formatting call or `strings.Join` with a slice or map, also inside an array or struct

  - `sync.Once`, a type switch, `defer` in a loop

  - a `range` over a map that adds entries to it

  - the result of a receive from a buffered channel that two goroutines receive from, in a program that also shares memory other than atomics, or has an `Add` and a `Wait` in two goroutines (use a channel with no buffer)

  - a map with string keys in a program that builds strings for other uses

  - a read of shared memory in a statement with a call, a receive or an atomic operation

  - a method with a pointer receiver of a type that is not a struct, and a method value ([#928](https://github.com/kitproj/go2lean/issues/928))

  - the other functions of `os`, the other methods of an `fs.FileInfo`, and `time.Time` ([#928](https://github.com/kitproj/go2lean/issues/928))

  - a function of another package that uses a package-level variable, and a function of another module ([#928](https://github.com/kitproj/go2lean/issues/928))

- more states (a few thousand today)

- proofs for any number of goroutines ([#713](https://github.com/kitproj/go2lean/issues/713))

- liveness with fairness ([#714](https://github.com/kitproj/go2lean/issues/714), [plan](docs/design/tla.md))

- `sync.Map` across goroutines ([#148](https://github.com/kitproj/go2lean/issues/148))

- known cases where a proof can be false:

  - outside a `//lean:system` program, a misuse of a mutex through another function or through a second name for the mutex ([what the check does not find](docs/trust.md))

### Standard library

Supported:

- common `strings` and `bytes` operations including Unicode 17 casing and simple folding

- `strconv` (with `Unquote`, `UnquoteChar`, `CanBackquote`, `QuotedPrefix`, and an exact `Quote` and the other quote functions)

- `fmt.Sprintln(args...)` with checked formatting methods and fresh unknown text ending in a newline

- `fmt` (including a plain `%d` of a named integer in `Sprintf` and the exact text of `fmt.Sprintf("%v", err)` and `"key %q: %v"` for an ordinary error)

- `bufio.ScanBytes`, `bufio.ScanLines`, `bufio.ScanRunes`, `bufio.ScanWords`

- the default `bufio.Scanner` of a new `strings.NewReader` or `bytes.NewReader` (`Scan`, `Text`, `Bytes`, `Err`)

- `os.IsNotExist` of `nil`, sentinels and errors that the model makes

- the sentinels `context.Canceled`, `context.DeadlineExceeded` and `http.ErrServerClosed`

- `errors.As` to an `*exec.ExitError` and its `ExitCode`

- `sort`

- `slices` ([value equality and sharing restrictions](docs/trust.md), with `Max`, `Min`, `IsSorted`, `BinarySearch`, `Compare`, `Compact`, `Concat`, `Repeat`, `Replace`, `Grow`, `Clip` and direct range loops over `slices.Backward`)

- `maps` (with `Equal`, `EqualFunc` and `DeleteFunc`)

- `slices.Collect`, `Sorted`, `SortedFunc` and `SortedStableFunc` of `maps.Keys`, `maps.Values` and `slices.Values`

- `cmp` (with `Less`)

- `unicode` (with `IsPunct`, `IsSymbol`, `IsControl`, `IsGraphic`, `IsMark`, `IsTitle` and `ToTitle`)

- `utf8`, `unicode/utf16.DecodeRune`

- `math/bits`

- `math/big.Int` through an owned `*big.Int` (`big.NewInt`, and `Set`, `SetInt64`, `Abs`, `Add`, `Sub`, `Mul`, `Div`, `DivMod`, `Sign`, `Cmp`, `IsInt64`, `Int64` and `String`, and `%d` of a `*big.Int` in `fmt.Sprintf`, with the restrictions of [docs/subset.md](docs/subset.md))

- `filepath.Match` and `filepath.ErrBadPattern` on Unix

- `path`, `path/filepath` (pure functions, [bounded joins](docs/subset.md) only, and `Abs`)

- the `encoding/binary` byte orders, `encoding/hex`

- direct `Encode`, `EncodeToString`, `EncodedLen` and `DecodeString` on [unchanged `base64.StdEncoding`](docs/subset.md)

- `database/sql/driver.Value` with the supported dynamic types of `any`

- `time`

- `os` (including `Chdir`, `Chmod`, `RemoveAll` and `MkdirTemp` with an opaque error)

- `filepath.Glob`, `exec.LookPath`, `debug.Stack`, `runtime.NumCPU`, `runtime.Version` and `syscall.Getenv` as inputs

- `json.Number.Int64` and `Float64` on direct values, with an opaque floating-point result

- `sort.StringSlice.Sort` on a fresh local slice with no shared backing store

- `FileInfo.ModTime` on a fresh, read-only local from `os.Stat`

- `runtime.FuncForPC` for nil tests and read-only `Name` and `FileLine` calls with unknown metadata

- [`runtime.Callers`](docs/subset.md) with unknown return addresses, a bounded count and writes to the reported prefix

- `io.ReadFull` (also into a part of a named array, including reads from the `crypto/rand.Reader` input)

- `net.Interfaces` as an input with read-only fields

- arrays of numbers from a `sync.Pool` ([the rules](docs/subset.md#tables-from-a-syncpool))

- `flag` (including read-only `FlagSet` methods and `Lookup` metadata, and registration and `Parse` of a local `ContinueOnError` set, including `Var` with an owned named string and identity callbacks)

- `log`, `regexp`

- `net/url` functions (a proof does not know the result for the few URLs on which Go 1.24 to 1.28 differ, and `Parse` and `ParseQuery` are errors in a module that can change `GODEBUG`: [the rules](docs/subset.md#neturl-and-regexp))

- `net/netip` address and prefix values (`ParseAddr`, `MustParsePrefix`, `Addr.IsValid`, `Unmap`, `WithZone`, `String`, and `Prefix.Contains`)

- `html.EscapeString`, `http.CanonicalHeaderKey`, and an `http.Handler` that code keeps and never calls

- `strings` and `bytes` rune searches (`IndexRune`, `IndexAny`, `LastIndexAny`)

- `CutPrefix` and `CutSuffix`, `SplitAfter` and `SplitAfterN`

- `strconv.AppendInt`, `AppendUint` and `AppendBool`

- `strconv.AppendFloat` with opaque digits, a bit-size check and the slice sharing restrictions

- the `bytes` versions of `Cut`, `SplitN`, `Replace`, `ToValidUTF8`, `Map` and the `…Func` searches and trims

- `bytes.Buffer` reads with `UnreadByte` and `UnreadRune`, and `Buffer.Grow` as an input with a fresh tick per call

- `strings.Reader` and `bytes.Reader` with `UnreadByte`, `UnreadRune`, `Seek`, `ReadAt`, `WriteTo` and `Reset`

- hexadecimal regexp escapes, and `Regexp.SubexpNames`, `Regexp.SubexpIndex`, `Regexp.Match`, `Regexp.FindIndex`, `Regexp.FindSubmatchIndex`, `Regexp.FindAllStringSubmatch`, all four `Regexp.FindAll…Index` methods, POSIX ASCII character classes, read-only byte `Regexp.Find`, `FindAll`, `FindSubmatch` and `FindAllSubmatch`, `Regexp.Longest` on a local variable, `Regexp.Split`, `Regexp.ReplaceAll`, `Regexp.ReplaceAllLiteral`, `Regexp.ReplaceAllStringFunc`

- `URL.ResolveReference`, `URL.JoinPath` and `URL.Redacted`

- read-only `net.IP`, `net.IPMask` and `*net.IPNet` (`net.ParseIP`, `ParseCIDR`, `IPv4Mask`, `IP.String`, `IP.To4`, `IPMask.String`, `IPNet.String`: no literals, writes, conversions or pointers: [restrictions](docs/subset.md))

- the first `Read` of a `csv.Reader` on a new `strings.Reader` (the error only against nil and `io.EOF`) and `csv.Writer` `Write` and `Flush` on a local `bytes.Buffer` ([restrictions](docs/subset.md))

- `url.ParseQuery`, `URL.Query` and `url.Values` through `Get`, `Has`, `Encode`, `Set`, `Add` and `Del` (no index, range, `delete`, element literal or pointer: [#358](https://github.com/kitproj/go2lean/issues/358))

- `json.Marshal` of a plain `string`, `map[string]string` or a value with a [supported local `MarshalText` method](docs/subset.md#json-text-marshaling), and `json.Unmarshal` into a local `string` or a fresh local `map[string]string` or `[]string` ([restrictions](docs/subset.md), [#358](https://github.com/kitproj/go2lean/issues/358))

- the counts and errors of writes to an opaque writer (`Write`, `WriteString`, `io.WriteString`, `io.Copy`, `fmt.Fprint`, `fmt.Fprintln`, `fmt.Fprintf`, which can panic, also when the results are dropped)

- `io.MultiWriter` of opaque writers given one by one

- `w == nil` and `w != nil` of an `io.Writer` as inputs

- `log` and `Logger` output (`Print*`, `Fatal*`, `Panic*`, with writer panics), `Logger.Writer`, `log.Writer`, and `Logger.Flags`, `Logger.Prefix`, `log.Flags`, `log.Prefix` and `flag.NFlag`

- [`flag.PrintDefaults`](docs/subset.md) with built-in flags and the default writer, discarding output

- `time.Duration.String`, Unix milliseconds and microseconds, `t.UTC().String()`

- `float64` operations and selected `math` functions, including the trigonometric and hyperbolic functions, `Cbrt`, `Hypot`, `Signbit`, `Copysign`, `Frexp`, `Ldexp`, `Modf`, `Nextafter`, `Remainder`, `FMA`, `Pow10`, `RoundToEven`, `Erf`, `Gamma`, the Bessel functions, and the rest of `math`

- the IEEE bit patterns of non-NaN `float64` and `float32` values

- read-only `reflect` type metadata and copied Boolean, integer and string payloads (`ValueOf` and `TypeOf` of an operand of a predeclared type, an unnamed pointer, slice, array or map of them, or a concrete pointer to a package-scope non-generic named struct or interface of a library package, including known empty-interface boxes, direct calls to private metadata helpers and closed `TypeOf` of named structs and composites with static interface components, and [tracked local struct fields](docs/reflect-fields.md), `Value.IsValid`, `Kind`, `Type`, `Type.Kind`, `Elem`, `Key`, `Len`, `Name`, `String`, `PkgPath`, `Kind.String`, and `==` of `Type`s: [docs/subset.md](docs/subset.md))

- `reflect.StructTag.Get` and `Lookup` on tag strings

- a function that sets the string fields of a struct that the caller gives as an `any`, through a `reflect.Value` ([docs/subset.md](docs/subset.md#writing-the-value-of-the-caller)): only `Elem`, `NumField`, `Field`, `CanSet`, `CanAddr`, `Kind`, `IsValid` and `SetString`

Still to do:

- more models ([#139](https://github.com/kitproj/go2lean/issues/139), [#60](https://github.com/kitproj/go2lean/issues/60))

- the rest of `regexp` and `net/url` ([#148](https://github.com/kitproj/go2lean/issues/148))

- the rest of `math/big`

- `io.Reader`/`io.Writer`

- the rest of `reflect` ([#851](https://github.com/kitproj/go2lean/issues/851)): payloads, struct fields, other defined type shapes, a `Type` or `Value` supplied by a caller, and the other methods that write ([#1910](https://github.com/kitproj/go2lean/issues/1910))

- known cases where a proof can be false:

  - `bits.Add`, `Add64`, `Sub` and `Sub64` with a carry that is not 0 or 1: Go leaves the result open, and the model has one ([#1946](https://github.com/kitproj/go2lean/issues/1946))

### Multi-package programs

Supported:

- calls between packages of the same module

- `gen`, `check` and `refute` of one package translate the packages that it imports

- `refute` and `run-diff` make and print the exported structs and named types of the other packages of the program, also instances of generic structs, [with some exceptions](docs/subset.md)

- instances of the generic structs, and of the [generic named types](docs/subset.md#named-types) of slices, maps and functions, of another package, with their methods

- a call of a function or a method that uses the variables or the `//lean:heap` nodes of its own package, such as `s.l.Add(v)` for a list of another package ([the rules](docs/subset.md))

- the `//lean:heap` nodes of another package of the module, if their code uses nothing else of that package: the importer gets a copy of them, also through a package in the middle that has them in its structs, as in golang-lru ([the rules](docs/subset.md#the-nodes-of-another-package))

- a use of a type or a function that the other package leaves out of its model is an error with the reason

- the sentinels of another package (`errors.Is(err, a.ErrX)`, `err == a.ErrX`), also through a variable whose value is another sentinel (`var ErrEOF = io.EOF`), and its other constant package-level variables in the model (`go_verify` knows the value of a number, a `bool`, a short string, and a struct of these)

- a package-level variable that another package of the module writes is not a constant of the model, and `gen` names the exported variables that a model takes as constants

- a struct with another field that does not translate: the model has the other fields, and the code that can see that one is an error ([the rules](docs/subset.md#a-field-with-no-model))

- an [`any`](docs/subset.md#any-and-type-assertions) that a function of another package takes or gives, also with a value of a type of another package in it, or in a field of a struct

- `fmt` can print a type of another package if go2lean finds, in that package, that its `String` or `Error` method is [pure](docs/subset.md)

- a value whose `String` or `Error` method has an effect, in a call of another package that can [neither print nor keep it](docs/subset.md)

Still to do:

- a struct with an embedded field that does not translate, or with one that holds a lock, a channel or a context ([#1789](https://github.com/kitproj/go2lean/issues/1789)): the model leaves out the whole struct

- an interface of another package, and an interface of the package in a field of a struct ([#751](https://github.com/kitproj/go2lean/issues/751))

- printing a type of another package whose `String` or `Error` method calls or prints an interface ([#146](https://github.com/kitproj/go2lean/issues/146))

- `go_verify` that unfolds a constant variable of another package whose value is an array, a long string, or a struct with fields that are not of a basic type

- a package-level variable that holds a function of the package (an error)

- third-party modules, with models shared by their owners ([#78](https://github.com/kitproj/go2lean/issues/78))

### Tooling

Supported:

- `init -migrate` (moves the proofs of the `lean/` layout of v0.4.0 and earlier)

- `check` (for the files that `go list` gives, and it rejects a build that the models are not for: [docs/trust.md](docs/trust.md))

- Lean modules of your own for the definitions of contracts (`//lean:import`)

- `refute`, `mutate`, `run-diff`

- `run-diff` of `//lean:system` programs in many schedules

- `explore`

- the axiom check (it lists the havoc and assumption models that the proofs reach)

- `needs` (it lists the same for the translated code, the status of a library call with no model, and the gaps inside a goroutine, a `select` or a deferred literal that it rejects)

- `lock` and `contracts.lock` (a changed contract fails `check`, unless Lean proves it at least as strong; so does a changed constant or `//lean:def` function that it names), also for a function literal with a contract

- a check of what the body of a `//lean:trusted` function can change, keep, write after it returns and read ([the rules](docs/subset.md))

- the Unicode version of the models (17.0.0, Go 1.27.4): `check` and `run-diff` say when a result depends on it and the `go` command has another ([docs/trust.md](docs/trust.md))

Still to do:

- a contract that means less because a type changed, or something that the body of a `//lean:trusted` function calls: `contracts.lock` does not see it ([what it does not see](docs/agents.md#the-contract-lock))

- the stronger-contract check for methods, named types, pointers, inputs, generics and `//lean:always` ([#352](https://github.com/kitproj/go2lean/issues/352); those still need a new lock)

- `run-diff` and `explore` for a `main` that calls a `//lean:system` function ([#1083](https://github.com/kitproj/go2lean/issues/1083))

- `run-diff` for a package whose `TestMain` ends the tests ([#1084](https://github.com/kitproj/go2lean/issues/1084))

- `mutate` for `//lean:system` programs, and the weak contracts it finds in the examples ([#186](https://github.com/kitproj/go2lean/issues/186))

- opaque models in `run-diff` ([#149](https://github.com/kitproj/go2lean/issues/149)): it compares no result that depends on one, and none of a function that can read a constant of the run, such as `os.Args`, if the result is not the one of Go

- kernel limits in `check` ([#149](https://github.com/kitproj/go2lean/issues/149))

- what a `//lean:trusted` body can do that go2lean does not see, where a proof can be false: rarer forms, listed under "The body of a trusted function" in [docs/subset.md](docs/subset.md)
