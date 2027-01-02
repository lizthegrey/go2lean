# Draft: report to blang/semver

A draft for a maintainer of go2lean to post upstream (#255: a clean bill of health is reported too). Not filed. Recheck the pinned version and results before filing.

---

**Title:** Parser safety and the order of versions in v4.0.0

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on `github.com/blang/semver/v4` **v4.0.0** as part of a small corpus of popular modules, and found **no bug**. This issue is a report of what was proved, so that it is on record; there is nothing to fix, and you can close it.

**What is proved**, for every input, with the Lean kernel:

1. `Parse(s)` does not panic, for any string `s`.
2. `Version.Compare` is a total order: the result is -1, 0 or 1, `v.Compare(v)` is 0, `o.Compare(v)` is `-v.Compare(o)`, and "less than or equal" is transitive.
3. `v.Compare(o)` is 0 exactly when the three numbers and the prerelease identifiers are the same. Build metadata does not count.
4. `Sort` returns the same versions in that order.
5. `ParseTolerant` does not panic, for a string of at most 2^60 bytes.

**How.** The contracts are comments, in a patch over v4.0.0; the code is not changed. The proofs and the patch are in [`corpus/blang-semver`](https://github.com/kitproj/go2lean/tree/main/corpus/blang-semver) of the go2lean repository, and `make corpus` checks them again. No function is assumed correct without a proof (no `//lean:trusted` contract). Besides the proofs, the Lean model and the Go code were run on the same inputs with no difference.

**What the proofs do not cover:**

- Which strings `Parse` accepts, and the version that it returns.
- The text of `Version.String`, `ParseRange`, `Version.UnmarshalJSON` and `Version.Scan`.
- The proofs are about a Lean model of the Go code. They trust go2lean's translation, and its models of the standard library functions that the code uses, including `strings.SplitN`. The check lists four of them as not exact, or as assumptions: `strconv.ParseUint`, `strconv.Atoi`, `fmt.Errorf` and `sort.Sort`; [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted.

This is a result about one version, v4.0.0, not a guarantee about the package or later versions.

Thank you for the package.
