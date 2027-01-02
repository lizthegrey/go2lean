# Draft: report to pkg/errors

A draft for a maintainer of go2lean to post upstream (#255). Agents do not file it. The repository may be archived, and then there is no place to post it. Before filing: search the project's issues, and recheck the pinned version.

---

**Title:** A machine-checked proof about `Cause` and `Wrap` (v0.9.1)

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on `github.com/pkg/errors` **v0.9.1**, as part of a small corpus of popular modules. We found no bug in the functions that we looked at.

**What is proved**, with the Lean kernel:

- For an error with no `Cause` method, and any number of calls of `Wrap`, `WithMessage` and `WithStack` on it, `Cause` does not panic, ends, and gives the error back: one with the same type, fields and text. (The proof does not say that it is the same pointer.)
- `Wrap(err, message)` is nil exactly if `err` is nil, and its text is the message, `": "`, and the text of `err` (for texts of less than 2^61 bytes).

**What is not proved:** anything about `Cause` for an error type of another package with a `Cause` method (one that gives itself makes the loop endless); what the `Format` methods print; what is in the stack; the text of `Errorf`, `Wrapf` and `WithMessagef`; `Is` and `As`; anything about time or memory.

**How.** The contracts are comments, in a patch over v0.9.1; the code is not changed. The proofs and the patch are in [`corpus/pkg-errors`](https://github.com/kitproj/go2lean/tree/main/corpus/pkg-errors) of the go2lean repository. No function is assumed correct without a proof. The proofs trust go2lean's translation; [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted.

This is a result about one version, v0.9.1, not a guarantee about the package or later versions.

Thank you for the package.
