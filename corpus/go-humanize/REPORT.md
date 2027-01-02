# Draft: report to dustin/go-humanize

A draft for a maintainer of go2lean to post upstream (#255: a clean bill of health is reported too). Not filed. Recheck the pinned version and results before filing.

---

**Title:** `ParseBytes` on whole units in v1.1.0

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on `ParseBytes` of `github.com/dustin/go-humanize` **v1.1.0** as part of a small corpus of popular modules, and found **no bug**. This issue is a report of what was proved, so that it is on record; there is nothing to fix, and you can close it.

**What is proved**, with the Lean kernel:

1. `ParseBytes(s)` does not panic, for any string `s` of at most 2^60 bytes.
2. For every `uint64` value `n` and every unit name in the package's table, and the names that `Bytes` and `IBytes` print, `ParseBytes` of `n`, nothing or one space, and the name returns exactly `n` times the unit when that fits in 64 bits, and the error `too large` when it does not.

**How.** The contracts are comments, in a patch over v1.1.0; the code is not changed. The proofs and the patch are in [`corpus/go-humanize`](https://github.com/kitproj/go2lean/tree/main/corpus/go-humanize) of the go2lean repository, and `make corpus` checks them again. No function is assumed correct without a proof (no `//lean:trusted` contract).

**What the proofs do not cover:**

- Numbers with a decimal point or commas, apart from the absence of a panic.
- `Bytes`, `IBytes` and the rest of the package.
- The proofs are about a Lean model of the Go code. They trust go2lean's translation, and its models of the standard library functions that the code uses, including `strconv.ParseFloat` (only that 1 to 20 decimal digits give a nil error), `strconv.ParseUint`, `strings.ToLower` and `unicode.IsDigit`; [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted.

This is a result about one version, v1.1.0, not a guarantee about the package or later versions.

Thank you for the package.
