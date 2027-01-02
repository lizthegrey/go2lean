# github.com/hashicorp/go-version v1.9.0

The headline theorems, written in [#1645](https://github.com/kitproj/go2lean/pull/1645) before the proofs:

| Theorem | Status |
|---|---|
| `v.Compare(o)` does not panic, always ends, and gives -1, 0 or 1, for two versions that are not nil | **Proved** for versions of at most 2^56 segments, with a prerelease and metadata of at most 2^60 bytes each: `Compare_returns` |
| `Compare` is a total order on a class of versions, and gives 0 only for the same segments and the same prerelease | **Proved** for the class below: `Compare_order`. It is **false** for all versions ([#1644](https://github.com/kitproj/go2lean/issues/1644)) |

## The class of versions

`Ordered n v` in `proofs.lean`, for one number `n`:

- `n` segments, none negative;
- no prerelease, or a prerelease in which the first part is a number or a word, and **each part after the first is a number**. The parts are between dots. A number has only digits, no leading zero, and is below 2^63. A word starts with a letter;
- no `+` in the prerelease. `NewVersion` never puts one there.

So `1.2.3`, `1.2.3-rc1`, `1.2.3-beta.2` and `1.2.3-7` are in the class, and `Compare` orders them. These are not in it, and SemVer permits them: `1.2.3-alpha.beta`, `1.2.3-1a`, `1.2.3--a`. **Two versions with a different number of segments are never in one class**: `1.2.3` and `1.2.3.0` have no order here.

## Why not all versions

`Compare` is not an order for all versions that `NewVersion` accepts:

- a cycle: `1.0.0-a` < `1.0.0-a.1` < `1.0.0-a.b` < `1.0.0-a`;
- `1.0.0.0` is equal to `1.0.0-a` and to `1.0.0`, and `1.0.0-a` is less than `1.0.0`;
- `1.0.0-01` and `1.0.0-1` are each less than the other.

[#1644](https://github.com/kitproj/go2lean/issues/1644) has these and a reproducer.

The first text of the claim had a class that was too large: it let a word start with digits. We found the counterexample `1.0.0-99999999999999999999a` when we wrote the proof. 1,242 versions compared in Go had not shown it.

## What the proofs do not cover

- **That a version that `NewVersion` gives is in the class.** The theorems are about the fields of a `Version`. Nothing is proved about `NewVersion`, `NewSemver` or the constraints.
- **That the order is the one of SemVer.** The theorem says that `Compare` is an order on the class, and not which one.
- `LessThan`, `Equal` and the other methods that use `Compare`, other than that they do not panic, where they have a contract that says so. `Equal` is not translated.
- `sort.Sort` of a `Collection`.
- Time and memory. [docs/trust.md](../../docs/trust.md) says what else is trusted.

## The contracts

`contracts.patch` adds only comments. No function is `//lean:trusted`. Six functions outside the claim have `//lean:may_panic`: `Constraint.Check`, and `Less`, `Swap` and `String` of the two slice types. The order laws come from the entry of [`blang/semver`](../blang-semver/README.md).

## Tests

These are not proofs. There is no `probes.txt`, because `refute` gives a function one argument, and `run-diff` skips `Compare`, because it cannot make a `*Version`. So we compared `Compare` in Go and in the Lean model by hand, once: all 63,504 pairs of 252 versions that `NewVersion` gives, with the counterexamples above among them. The results are the same.
