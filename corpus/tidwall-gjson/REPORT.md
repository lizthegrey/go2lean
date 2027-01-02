# Draft: report to tidwall/gjson

A draft for a maintainer of go2lean to post upstream (#255). Agents do not file it. Before filing: search the project's issues, and recheck the pinned version.

---

**Title:** A machine-checked proof about `ValidBytes` (v1.21.3)

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on `github.com/tidwall/gjson` **v1.21.3**, as part of a small corpus of popular modules.

**What is proved**, with the Lean kernel, about `ValidBytes`, for an input of at most 1 MB (2^20 bytes):

- The call does not panic, and it ends.
- It gives true if and only if the input is a JSON text by the grammar of RFC 8259. Strings are bytes: neither the grammar nor the code checks that they are valid UTF-8.

**What is not proved:** anything about `Valid`, which gets the bytes of its string with `unsafe`; `Get`, `Parse` and the path language; an input of more than 1 MB; the time and the memory that a call uses.

**How.** The contracts are comments, in a patch over v1.21.3; the code is not changed. The proofs and the patch are in [`corpus/tidwall-gjson`](https://github.com/kitproj/go2lean/tree/main/corpus/tidwall-gjson) of the go2lean repository. No function is assumed correct without a proof. The proofs trust go2lean's translation; [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted.

This is a result about one version, v1.21.3, not a guarantee about the package or later versions.

Thank you for the package.
