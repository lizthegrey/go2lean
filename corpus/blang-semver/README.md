# github.com/blang/semver/v4 v4.0.0

The headline theorems, written in [#1502](https://github.com/kitproj/go2lean/pull/1502) before the work started:

| Theorem | Status |
|---|---|
| `Parse` never panics, on any string | **Proved**: `Parse.correct` |
| `Version.Compare` is a total order | **Proved**: `Version.Compare.correct`, `compare_refl`, `compare_antisymm` and `compare_trans` |

## What is proved

`make corpus` checks these, under the axiom check, with no `//lean:trusted` contract:

- **`Parse` never panics and always ends, on any string.** The proof covers the split at the dots, the three numbers, the prerelease identifiers and the build metadata. The theorem says nothing about which strings `Parse` accepts, or about the version that it returns.
- **`Compare` is a total order**, for any two or three `Version` values, also ones that `Parse` never returns:
  - `Version.Compare.correct`: it does not panic, and the result is -1, 0 or 1.
  - `compare_refl`: `v.Compare(v) == 0`.
  - `compare_antisymm`: `o.Compare(v) == -v.Compare(o)`.
  - `compare_trans`: `a.Compare(b) <= 0` and `b.Compare(c) <= 0` give `a.Compare(c) <= 0`.
- **When the result is 0** (`compare_eq_zero`): exactly when major, minor and patch are the same, and the lists of prerelease identifiers are the same. An identifier counts as its number if `IsNum` is true, and as its text if not. So `Compare` is a total order on what it reads, and a total *preorder* on `Version`: `1.0.0+a` and `1.0.0+b` compare equal, as the SemVer specification asks.

More, beyond the headline:

- **`Sort` sorts** (`sort_sorted`): it does not panic, the result has the same versions, and no version is less than one before it. It rests on the library's model of `sort.Sort`. The order of versions that compare equal is not known.
- `ParseTolerant` does not panic on a string of at most 2^60 bytes. The model of `strings.Join` and `+` stops with a panic when a text gets to 2^63 bytes, so a bound is necessary. No machine has a longer string.
- `Version.String`, `Version.Value` and `Version.MarshalJSON` do not panic on a version with at most 2^20 prerelease identifiers and 2^20 parts of build metadata, of at most 2^37 bytes each. `append` panics when a text gets to 2^63 bytes, so a bound is necessary. The function `FinalizeVersion` never panics: it clears both lists first. `PRVersion.String` never panics, and its result has at most 2^37 bytes or is no longer than the text of the identifier. The theorems bound the size of the text and say nothing else about it.
- With only the default contract (the function does not panic): `Make`, `Validate`, `NewPRVersion`, `NewBuildVersion`, `FinalizeVersion` (the method), `PRVersion.Compare`, `Equals`, `EQ`, `NE`, `GT`, `GTE`, `GE`, `LT`, `LTE` and `LE`. `IncrementMajor`, `IncrementMinor` and `IncrementPatch` need a pointer that is not nil.
- `Versions.Swap` and `Versions.Less` need two indexes in range. `Range.OR`, `Range.AND` and `rangeFunc` only make a function, and their proofs say nothing about a call of it.
- `MustParse` panics by design, so it has `//lean:may_panic`. `incrementMajorVersion` and `incrementMinorVersion`, helpers of `ParseRange`, have it too, because nobody has proved more about them yet.

## What the proofs do not cover

- The text that `Version.String` gives, so there is no round trip `Parse(v.String()) == v`.
- `ParseRange` and most of `range.go`, `Version.UnmarshalJSON` and `Version.Scan`.
- That `Compare` agrees with the precedence rules of the SemVer specification. The theorems are about order laws. `verCmp` in `proofs.lean` says exactly what `Compare` computes (`Version.Compare_eq`), for a person to compare with the specification.
- The proofs rest on the models of the standard library that the axiom check lists: `strconv.ParseUint`, `strconv.Atoi`, `fmt.Errorf` and `sort.Sort`. [docs/trust.md](../../docs/trust.md) says what else is trusted.

## Go and Lean on the same inputs

`run-diff` made 1,560 calls: 0 differ, and 40 have a result that the model does not know. Its random strings are almost never a version, so `probes.txt` has inputs that parse, and one for each kind of error.

The probes have no result with a prerelease, because `refute` prints such a result in two different ways ([#730](https://github.com/kitproj/go2lean/issues/730)). When this entry was made, 18 versions, 16 of them with a prerelease, were compared field by field by hand, and `Compare` on all 324 pairs of them. Go and Lean agreed. `make corpus` does not repeat that.

## The contracts

`contracts.patch` adds only comments: the range of the result on the two `Compare` methods, `perm` on `Sort`, the bounds and nil checks above, an invariant on each loop of `Parse` and `ParseTolerant`, and the `//lean:decreases` that two `for` loops need. `Parse` and `ParseTolerant` have `//lean:weak`, because their contracts promise only that there is no panic.

`Compare` needs more than its contract for the order laws, so `proofs.lean` first proves that it returns `verCmp`, a function with no loop, and then proves the laws of `verCmp`.

## What is left

`gen` translates 46 of 54 functions. The two headline functions had no gap: they needed only comments. `needs -all` lists one library function with no model (`encoding/json.Unmarshal`) and 8 kinds of construct at 16 places. The ones that would add the most are `fallthrough`, and a function value that holds the memory of an argument, for `ParseRange`.

The round trip `Parse(v.String()) == v` has no gap in the translation now, and nobody has proved it.

