# The corpus: proofs on popular Go modules

The MVP of go2lean is 20 projects: 19 popular Go libraries proved, and Kit ([#255](https://github.com/kitproj/go2lean/issues/255)). [#1468](https://github.com/kitproj/go2lean/issues/1468) has the list and the order. The corpus is where the proofs are: popular Go modules, each at a pinned version, each with headline theorems that were chosen before the work on the module started. `make corpus` runs them all.

## Run it

```sh
make corpus                                   # all modules
make corpus-gen                               # only the translation: seconds, and it checks no proof
./scripts/corpus.sh corpus/google-uuid        # one module (build lean/ first)
CORPUS_WORK=/tmp/corpus make corpus           # keep the scratch modules
```

For each module, `scripts/corpus.sh`:

1. fetches the module at its pinned version (`go mod download`) and copies it to a scratch directory;
2. checks that `contracts.patch` adds or removes only Go comment lines in `.go` files, and applies it, so the code of the library does not change;
3. makes the Lake project (`go2lean init`, with the library in `lean/` of this checkout) and puts `proofs.lean` in place as `<pkg>_proofs.lean`;
4. runs `go2lean check` (translation, the build, the axiom check), `run-diff`, `needs -all`, and `refute` on each input of `probes.txt`, whose Go and Lean results must be the same;
5. prints a summary: the theorems and contracts checked, the `//lean:trusted` list, the differences that `run-diff` found, the probes, the `needs -all` counts, and the share of the functions that `gen` translates (item 3 of #255).

The exit status is 1 if a module fails: a proof, the axiom check, a difference in `run-diff` or in a probe, or a patch that changes code.

## A module

| File | What it is |
|---|---|
| `module.txt` | `path@version` |
| `goflags.txt` | Only if the proofs are for one build of the module: the `-tags` flag of it. Each public claim must name the tag |
| `package.txt` | Only if the proofs are for a package that is not at the root of the module: its directory |
| `contracts.patch` | The `//lean:` contracts, as a patch over the pinned version: comment lines only |
| `proofs.lean` | The proof file, with the proofs written by hand. (Not named `*_proofs.lean`, so that the axiom check of this repository does not take it as a proof of an example.) |
| `probes.txt` | Inputs for `refute`, one call on each line, for the paths that the random inputs of `run-diff` do not reach |
| `README.md` | The headline theorems, what is proved, the blockers |
| `REPORT.md` | The draft of the upstream report: the bugs found, or a clean bill of health. A maintainer files it; agents do not |

The rules are those of #255: the library's code is not changed; `//lean:trusted` is allowed but listed, and it holds at most 10% of the functions that a theorem reaches; a bug is not a reason to drop a theorem.

## Status

The [progress site](https://kitproj.github.io/go2lean/) counts a module as proved if its status starts with "both proved". Write "Not counted" in the status if it must not count yet. For a module with two rows, the site reads only the last one.

| Module | Version | Headline theorems | Status |
|---|---|---|---|
| [`google/uuid`](google-uuid/README.md) | v1.6.0 | `Parse` never panics: **proved**. `Parse(u.String()) == u`: **proved** with nil error | both proved |
| [`blang/semver`](blang-semver/README.md) | v4.0.0 | `Parse` never panics: **proved**. `Compare` is a total order: **proved** (a preorder on versions that differ only in build metadata) | both proved |
| [`Masterminds/semver`](masterminds-semver/README.md) | v3.5.0 | `Compare` is a total order: false for some `Version` values, **proved** for those with a valid prerelease (a preorder: it ignores the metadata). `NewVersion` never panics: **proved** with the default `CoerceNewVersion`, and its versions have a valid prerelease | both proved, the first with a precondition |
| [`hashicorp/go-version`](hashicorp-go-version/README.md) | v1.9.0 | `Compare` never panics, and gives -1, 0 or 1: **proved** for two versions that are not nil (at most 2^56 segments, 2^60 bytes of text). `Compare` is a total order: false for all versions ([#1644](https://github.com/kitproj/go2lean/issues/1644)), **proved** for a class: the same number of segments, and no prerelease or one whose parts after the first are numbers | both proved, the second for a class of versions |
| [`iancoleman/strcase`](iancoleman-strcase/README.md) | v0.3.0 | `ToSnake` never panics and always ends, up to 2^39 bytes: **proved**. It changes only the case of ASCII letters, the separators and the white space at the two ends: **proved** for the same inputs. Nothing about where the `_` go, or about `ToCamel` | both proved |
| [`oklog/ulid`](oklog-ulid/README.md) | v2.1.2 | `UnmarshalText` never panics and always ends, for an `id` that is not nil: **proved**. It gives back each ULID that `String` writes, with a nil error: **proved**. Nothing about `Parse`, which depends on an order of evaluation that the Go spec doesn't give | both proved |
| [`pkg/errors`](pkg-errors/README.md) | v0.9.1 | `Cause` never panics, always ends and gives the original error (the same type, fields and text; the proof does not say the same pointer), for an error with no `Cause` method and any number of `Wrap`, `WithMessage` and `WithStack` on it: **proved**. `Wrap` gives nil exactly for nil, and its text is the message, `: ` and the text of the error: **proved** for a message of at most 2^61 bytes and a text of at most 2^62. Nothing about a `Cause` method of another package, or about what `%+v` prints | both proved |
| [`dustin/go-humanize`](go-humanize/README.md) | v1.1.0 | `ParseBytes` never panics, up to 2^60 bytes: **proved**. It round-trips on whole units: **proved** (no claim on a decimal point) | both proved |
| [`cespare/xxhash`](cespare-xxhash/README.md) | v2.3.0, **only with `-tags=purego`** | `Sum64` never panics: **proved**. `Sum64(b)` is the XXH64 hash of `b` with seed 0: **proved**. Nothing about the assembly, which amd64 and arm64 use without the tag | both proved, for the `purego` build |
| [`joho/godotenv`](joho-godotenv/README.md) | v1.5.1 | `UnmarshalBytes` never panics and always ends: **proved** up to 2^60 bytes, **with one exception**: a value of 2^63 bytes or more, which only an input with a `$` or a `\` can ask for (memory is not modelled). A simple line `K=V` gives the map `{K: V}`: **proved** (no claim about the error) | both proved, the first with an exception |
| [`hashicorp/golang-lru`](golang-lru/README.md) | v2.0.7, **the package `simplelru`** | It is safe and bounded: **proved** for a size from 1 to 2^62 - 1 (also in `Resize`), a nil callback and one goroutine. It is an LRU cache: **proved** for the same. Nothing about `Purge`, or keys with a float or an interface | both proved, only for `simplelru`. Not counted in the 20: the cache at the root of the module has to be proved too ([#1603](https://github.com/kitproj/go2lean/issues/1603)) |
| [`hashicorp/golang-lru`, `Cache`](golang-lru-cache/README.md) | v2.0.7, the package at the root | Each call returns what an LRU cache returns, in the order in which the calls get the lock, for any number of goroutines: **proved** for a cache from `New` with a size from 1 to 2^62 - 1, **if each call finds under the lock what the call before it left**. None of these calls panics: **proved** for the same. `Contains` has a theorem of its own, for one call. Nothing about `Purge`, `PeekOrAdd`, `Resize`, a callback, or keys with a float or an interface | both proved, with the condition on the lock. Not counted in the 20 yet ([#1935](https://github.com/kitproj/go2lean/issues/1935)) |
| `spf13/pflag` | | parsing never panics; the last value of a flag wins | not started |
| [`tidwall/gjson`](tidwall-gjson/README.md) | v1.21.3 | `ValidBytes` never panics and always ends, up to 1 MB (2^20 bytes): **proved**. It is true exactly for the JSON texts of RFC 8259: **proved** for the same inputs (it does not check UTF-8). Nothing about `Valid` or `Get` | both proved, for up to 1 MB |

[demand/ranking.md](demand/ranking.md) lists what the headline functions of these libraries, and of the ones to come, still need from the standard library.

Limits of the script: one package of the module; the comment check reads the lines of the patch, so a `//` line inside a raw string literal would pass it (none of the patches has one). The nightly corpus workflow runs this check.
