# Standard library inventory

Run from the repository root. The reference toolchain is Go 1.24.11 on
linux/amd64 with cgo disabled. `-version=current` allows another local
toolchain and reports its version. Compare counts only for the same version.

```sh
GOTOOLCHAIN=go1.24.11 go run ./cmd/stdinventory -summary
GOTOOLCHAIN=go1.24.11 go run ./cmd/stdinventory -json > inventory.json
uuid=$(go mod download -json "$(cat corpus/google-uuid/module.txt)" | sed -n 's/^[[:space:]]*"Dir": "\(.*\)",$/\1/p')
GOTOOLCHAIN=go1.24.11 go run ./cmd/stdinventory -corpus "$uuid" -summary
```

Pass `-corpus dir` or `-survey dir` once per source tree. Each occurrence
adds another weight, so supply disjoint directories within each group.
Without a source tree the corresponding percentage is unavailable. A
package load or type error fails the command instead of dropping calls.
The tool uses `go list -deps -export` and the selected toolchain's
`go/types` importer. It may compile dependencies, but does not run their tests.

## Reference measurement

With the pinned toolchain, 874 of 11,123 declarations have mappings.
The table counts 77 translations, 669 hand models and 128 entries with
unknown results. In the survey below, 5,081 of 6,133 direct call sites
target a mapped declaration (82.84%). Of those same 6,133 calls, 1,545
target entries marked exact after excluding known restrictions (25.19%),
including seven `html.EscapeString` calls, six `http.CanonicalHeaderKey`
calls, 20 `reflect.StructTag.Get` calls, two `reflect.StructTag.Lookup`
calls, and nine `net/netip` value operations. Three of the header calls have dynamic arguments, and three are
closed package initializers with constant string arguments. The survey has
three more mapped `net/netip` calls: two `ParseAddr` calls that compare the
error with nil, and one `MustParsePrefix` call.
The 37 `reflect` mappings account for 1,171 mapped sites, of which
1,079 are restricted. The scan accepts represented concrete operands,
methods on their direct results, and closed immutable package initializers.
It restricts unknown interface operands, unsupported defined or nested
types and receivers it cannot trace.
The four scalar getters contribute 82 restricted sites because the
inventory cannot trace their receivers.
The local field and pointer restrictions add 319 raw mapped sites,
all restricted because the inventory cannot establish the exact local
origins for those operations.
The scan treats all 14 `flag.FlagSet.Var` sites as restricted because it
cannot verify ownership or callback behavior.
Closed concrete metadata admits 18 more `reflect.TypeOf` calls and one
`reflect.Type.Elem` call. These are shape checks at the call site.
One of the two `os.ProcessState.ExitCode` sites is restricted: it is not the
promoted method of an `*exec.ExitError`.
The one `io.MultiWriter` site is restricted: it gives a slice of writers.
The seven `sync.Pool.Get` and nine `sync.Pool.Put` sites are not supported
either: the model covers only pools of arrays of numbers, and these pools (in
chi, go-toml and logrus) hold structs, buffers or encoders. The scan does not
mark them as restricted, so they were read by hand.
Of 11 `os.Chdir` calls in urfave/cli, `needs -all` rejects the call in
the function literal in `topRunAction` (internal/build/build.go:182).
The other ten map to fresh error inputs. This says nothing about
whether the surrounding functions translate.
The models of `Host.lean` and `syscall.Getenv` map 14 sites, and 12 of them
count: three `filepath.Glob`, two `exec.LookPath`, two `syscall.Getenv`, and one
each of `debug.Stack`, `os.MkdirTemp`, `os.RemoveAll`, `runtime.NumCPU` and
`runtime.Version`. The other two are the `os.Chmod` call in urfave/cli, whose
mode is not a constant, and the `debug.Stack` call in a function literal in chi
(middleware/recoverer.go:34). The scan does not mark them as restricted.
All seven direct `base64.StdEncoding` sites pass the call checks. The scan
checks the receiver and the fresh source of `Encode`. The translator also
checks for replacement and escape of the encoding. On the same 25 pins,
`needs -all` loses seven missing calls and pflag's `bytesBase64Value.String`
and `Set` translate. Other diagnostics remain in pflag's conversion helper,
chi's initializer and yaml's decoder and encoder. In particular, yaml uses
a fresh `[]byte(s)` source, but creating the two slices of its destination
buffer still fails the shared-memory check.

The scan maps all seven `flag.PrintDefaults` calls. Six `usage` functions
now translate, three in BurntSushi/toml and three in pelletier/go-toml/v2.
Exclude the seventh call by hand. In tablewriter's cmd/csv2table/csv2table.go:48
it reads an input in a function literal, which `needs -all` rejects (#138).
The six counted calls assume discarded output and leave the exact count unchanged.

Of three mapped `runtime.Callers` calls, count pkg/errors stack.go:166 and
logrus entry.go:257. Exclude logrus entry.go:241 by hand because it reads an
input in a function literal (#138). The two direct calls still have later
slice expressions that fail the shared-memory check at stack.go:167 and
entry.go:258. Neither enclosing function becomes translatable.
The addresses are opaque, so the exact count stays the same.

Count six direct calls on `json.Number` values. BurntSushi/toml
(encode.go:265,268), mapstructure (mapstructure.go:649,784) and
pelletier/go-toml/v2 (marshaler.go:1469,1472) each call `Int64` and `Float64`.
The first two modules obtain numbers through unsupported type assertions.
The inventory counts the method calls independently of those assertions.
Neither parser adds an exact site. The scan excludes pointer receivers,
promoted methods and method expressions.

The scan maps five `runtime.FuncForPC`, three `Name` and two `FileLine`
calls. Count the six in pkg/errors (stack.go:24–49). Exclude both
calls on each of two lines by hand. In logrus entry.go:245 the lookup
reads an input in a function literal (#138). In BurntSushi/toml lex.go:1176
the PC comes from an unsupported reflected function pointer. No result
contributes to the exact count.

The one `FileInfo.ModTime` call in urfave/cli (app.go:143) reads a fresh
local from `os.Stat`. The inventory and translator check the binding and
all uses of that local. The modification time is opaque and adds no exact site.

The one `sort.StringSlice.Sort` call in pflag (flag.go:255) sorts a fresh
local created by `make`. It adds one exact call. The map of pointers in
`sortFlags` still blocks translation. The scan checks the receiver before
the translator simplifies local aliases, so it can exclude a call that
translates after that rewrite.

The three `filepath.Match` calls in BurntSushi/toml (internal/toml-test/runner.go
lines 279, 303 and 334) count as exact on Unix. The separate needs survey
reported only two missing uses, at lines 303 and 334. The inventory counts
direct calls even in functions with other blockers.

The two mapped gorilla/mux calls to `http.NotFoundHandler` and
`http.RedirectHandler` count as non-nil handlers with unknown behavior.
Neither adds an exact site.

The scan maps all three `fmt.Sprintln(args...)` calls. It checks the slice
form and excludes an untyped nil. Count only logrus entry.go:300. Exclude
Cobra command.go:1441 and 1456 by hand because `needs -all` still rejects
a possible user-defined String method at both calls. No enclosing function
becomes translatable. The text is opaque apart from the final newline and
the size bound.

All three `strconv.AppendFloat` calls map to a model with opaque digits.
Count the append wrapper in go-toml/v2 marshaler.go:1489. Exclude the two
logrus text_formatter.go calls at lines 370 and 372 by hand. Both pass
`raw[:0]` and assign the result to `num`, which the sharing check rejects.

The README uses 3,957 sites (64.51%) after subtracting the restricted
`reflect`, `flag.FlagSet.Var`, `ExitCode`, `os.Chdir`, `os.Chmod`, `debug.Stack`, `flag.PrintDefaults`, `runtime.Callers`, runtime function metadata, `strconv.AppendFloat`, `fmt.Sprintln`
and `io.MultiWriter` sites and the 16 `sync.Pool` sites. Two restricted `hash.Hash.Write` calls
stay in the bar. The scan checks selected argument shapes. The named pointer and closed
initializer forms in #688 account for the increase from 19 to 51 counted
reflection metadata sites.
These counts measure declarations and static uses, not runtime test
coverage. The UUID module is also in the survey, so its separate corpus
count must not be added to the survey.

## Reading the output

The default output has a declaration table, ordered by the combined number
of call sites, then a package table and a total. The summary omits the first
table. Percentages are truncated to two decimal places.

* **Total** counts exported package constants, variables, types, functions,
  unsafe builtins and directly declared exported methods of named types
  visible through exported types or package variables. This includes
  `encoding/binary.bigEndian.Uint16`. Aliases do not duplicate methods.
  Fields, promoted copies, internal packages, vendored packages, commands
  and the predeclared universe are excluded.
* **Mapped** counts translated, hand-modelled and havoc entries in
  `status.tsv`. A model for some input shapes counts once. **Not yet**
  means no recorded dispatch, including helpers that still need translator
  integration. Some special cases, such as constants inlined by the Go
  type checker, can work without a recorded mapping. A **rejected** row
  names an explicit restriction.
* **Exact**, **assumption**, **havoc** and **unreviewed** describe the
  fidelity of mapped entries within the accepted subset. An assumption
  selects a behavior or relies on a stated restriction. Havoc means at least
  one branch uses an unknown value. An unreviewed entry contributes to
  mapped coverage only. Exact counts exclude unresolved Unicode version
  differences. Table entries are manual assessments, not proof results.
* **Corpus** and **survey** use separate denominators. Each counts direct
  call expressions resolved to an inventoried declaration in the requested
  packages' non-test Go files. Aliased imports, generics and methods count.
  Dependencies, calls through function variables and runtime frequencies
  do not. A mapped call site means the declaration has a mapping, even
  when the actual arguments prevent translation. **Restricted** counts a
  known subset of those cases, promoted writer calls and unsupported
  receivers such as `hash.Hash.Write`. **Exact** weights exclude those
  restrictions. Use `go2lean needs -all` to check actual translation.

For example, google/uuid v1.6.0 has 86 direct call sites in this scope.
82 refer to mapped declarations, including two calls of `Write` through
`hash.Hash` that the translator rejects. This does not establish that all
80 other sites translate.

## Reproducing the survey

The Go 1.24.11 run covers 25 of the 27 modules in [PLAN §8.29](../../PLAN.md).
Two versions require a newer toolchain. `github.com/fatih/color@v1.19.0`
requires Go 1.25.0 and `github.com/kitproj/kit@v1.5.0` requires Go 1.26.0.
Both are excluded from the survey denominator. The remaining modules
contain 6,133 direct standard library calls in scope. The corpus here is
only google/uuid. Its 86 sites also count once in the survey, so keep the
two totals separate.

Run this script from the repository root. It uses temporary copies for
pkg/errors, which lacks a go.mod, and yaml.v3, which needs a checksum for
gopkg.in/check.v1. The source files in the module cache are unchanged.

```sh
set -eu
export GOTOOLCHAIN=go1.24.11 GOMAXPROCS=2 GOWORK=off
work=$(mktemp -d)
set -- -summary
while read -r mod; do
    go mod download -json "$mod" > "$work/module.json"
    dir=$(sed -n 's/^[[:space:]]*"Dir": "\(.*\)",$/\1/p' "$work/module.json")
    test -d "$dir"
    case "$mod" in
        github.com/google/uuid@*) set -- "$@" -corpus "$dir" ;;
        github.com/pkg/errors@*)
            cp -R "$dir" "$work/errors"
            dir="$work/errors"
            chmod u+w "$dir"
            printf 'module github.com/pkg/errors\n\ngo 1.24\n' > "$dir/go.mod"
            ;;
        gopkg.in/yaml.v3@*)
            cp -R "$dir" "$work/yaml"
            dir="$work/yaml"
            chmod u+w "$dir" "$dir/go.mod"
            (cd "$dir" && go mod download gopkg.in/check.v1)
            ;;
    esac
    set -- "$@" -survey "$dir"
done <<'MODULES'
github.com/BurntSushi/toml@v1.6.0
github.com/Masterminds/semver/v3@v3.5.0
github.com/armon/go-radix@v1.0.0
github.com/blang/semver/v4@v4.0.0
github.com/cespare/xxhash/v2@v2.3.0
github.com/dustin/go-humanize@v1.1.0
github.com/emirpasic/gods@v1.18.1
github.com/go-chi/chi/v5@v5.5.0
github.com/google/btree@v1.1.3
github.com/google/uuid@v1.6.0
github.com/gorilla/mux@v1.8.1
github.com/hashicorp/golang-lru/v2@v2.0.7
github.com/joho/godotenv@v1.5.1
github.com/kelseyhightower/envconfig@v1.4.0
github.com/mitchellh/mapstructure@v1.5.0
github.com/olekukonko/tablewriter@v1.1.5
github.com/pelletier/go-toml/v2@v2.4.3
github.com/pkg/errors@v0.9.1
github.com/sirupsen/logrus@v1.10.2
github.com/spf13/cobra@v1.10.2
github.com/spf13/pflag@v1.1.0
github.com/tidwall/btree@v1.8.2
github.com/tidwall/gjson@v1.21.3
github.com/urfave/cli/v2@v2.27.7
gopkg.in/yaml.v3@v3.0.1
MODULES
go run ./cmd/stdinventory "$@"
```

## Maintaining status.tsv

The file is `internal/libstatus/status.tsv`, so that `go2lean needs` can embed it
(moved from this directory, #558).

Use the package import path, receiver name if present, and declaration
name as the key. The fourth column points to a declaration relative to
`lean/Go2Lean`. The last column records restrictions or remaining review.
The tests check the recorded declarations against Go exports, Lean names,
and both translation registries. Special dispatch outside the registries
needs manual review. `go2lean needs` and
`lean/scripts/CheckAxioms.lean` read the same file (#558): `needs` reports the
havoc and assumption rows that the translated code reaches, and the status of a
library call that has no model; the axiom check lists the rows that a proof
reaches. A row that is wrong shows up there.
