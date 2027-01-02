# github.com/Masterminds/semver/v3 v3.5.0

The headline theorems. #255 has them as "`Compare` is a total order; `NewVersion` never panics". The first is false for some `Version` values, so [#1520](https://github.com/kitproj/go2lean/pull/1520) states it with a precondition, written before the proofs.

| Theorem | Status |
|---|---|
| `Compare` is a total order on versions with a valid prerelease | **Proved**: `compare_refl`, `compare_antisymm` and `compare_trans` |
| A version from `NewVersion` has a valid prerelease | **Proved**: `NewVersion_valid` |
| `NewVersion` never panics, on any string | **Proved**: `NewVersion_valid` |

## What is proved

`make corpus` checks these, under the axiom check, with no `//lean:trusted` contract:

- **`Compare` is a total order** on versions that are `Valid`: the prerelease is empty, or the package's own `validatePrerelease` accepts it (and it has less than 2^63 - 1 bytes; no machine has a longer one). The result is -1, 0 or 1, `v.Compare(v)` is 0, `o.Compare(v)` is `-v.Compare(o)`, and "less than or equal" is transitive. `Compare` does not read the metadata, so it is a preorder on `Version`.
- **`NewVersion` never panics, on any string.** When its error is nil, it returns a version, and that version is `Valid`. So the order laws hold for all versions that `NewVersion` returns (`newVersion_antisymm` says it for two of them).
- **The precondition is needed** (`identifiers_not_antisymm`): the identifiers `1` and `01` are each less than the other. In Go, so are `New(1, 0, 0, "1", "")` and `New(1, 0, 0, "01", "")`. `New` says that it does not validate.

With a contract that says more than "no panic": `compareSegment`, `comparePrePart`, `comparePrerelease` and `Compare` return -1, 0 or 1, and `Prerelease` returns the field. With only the absence of a panic, for arguments that are not nil, indexes in range and texts of at most 2^62 bytes: `LessThan`, `LessThanEqual`, `GreaterThan`, `GreaterThanEqual`, `UnmarshalText`, `Original`, `validatePrerelease`, `validateMetadata`, `Collection.Less` and `Collection.Swap`; and with no condition `New`, `Version.String`, the other getters, and the marshal methods that translate.

## What the proofs do not cover

- **A program that changes `CoerceNewVersion` or `DetailedNewVersionErrors`.** They are exported variables, and the model takes them as constants with the values that the package gives them (`true`). With `CoerceNewVersion = false`, `NewVersion` uses other code, and the theorem says nothing about it.
- **`StrictNewVersion` has no proof that it does not panic.** Its contract is `//lean:may_panic`, which promises nothing here. So have `validateVersion`, `MustParse` (it panics by design), `IncPatch`, `IncMinor`, `IncMajor`, `SetPrerelease`, `SetMetadata`, `Version.MarshalJSON`, and the text methods of constraints.
- Which strings `NewVersion` accepts, and the numbers that it returns.
- That `Compare` agrees with the SemVer specification. **It does not** for a numeric identifier of 2^64 or more, which it compares as text: see `REPORT.md`. The order laws hold for these too.
- Constraints, `Equal`, and the JSON and SQL methods.
- The proofs rest on the models of the standard library that the axiom check lists, such as `regexp.MustCompile`, `regexp.Regexp.FindStringSubmatch` and `strconv.ParseUint`. The model of a match assumes that its step limit is enough. [docs/trust.md](../../docs/trust.md) says what else is trusted.

## Go and Lean on the same inputs

`refute` cannot print the `*Version` of the model, so `probes.txt` has only the two validators. When this entry was made, `NewVersion` was compared by hand on 641 strings (285 accepted; the fields, and whether the error is nil), and `Compare` on all 22,500 pairs of 150 of the versions. Go and Lean agreed on all. `make corpus` does not repeat that.

## The contracts

`contracts.patch` adds only comments. `Compare` needs more than its contract for the order laws, so `proofs.lean` proves that it returns `verCmp`, a function with no loop, for valid versions, and then the laws of `verCmp`.

The proofs needed two changes of go2lean: a package-level error of `fmt.Errorf` with constants (#1521), and a failed match of a regular expression that is nil (#1524).
