# Draft: report to joho/godotenv

A draft for a maintainer of go2lean to post upstream (#255). Agents do not file it. The size of an expanded value is already reported: [joho/godotenv#310](https://github.com/joho/godotenv/issues/310), with a patch that is a proposal. There is no answer yet. Before filing: read the answers there, search the project's issues, and recheck the pinned version.

---

**Title:** A machine-checked proof about the parser (v1.5.1)

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on `github.com/joho/godotenv` **v1.5.1**, as part of a small corpus of popular modules.

**What is proved**, with the Lean kernel, about `UnmarshalBytes` and `Unmarshal`:

- For any input of at most 2^60 bytes, the call ends, and it does not panic, with one exception: a value whose text would have 2^63 bytes or more. Only an input with a `$` or a `\` can ask for one.
- For a line `K=V` and a newline, where `K` has only letters, digits, `_` and `.`, and `V` has only visible ASCII characters other than `"`, `#`, `$` and `'`, the map has only the key `K`, with the value `V`.

**What we found.** The exception is about memory. A value can use the values before it, so each line can double the size, and there is no limit: in our test, 295 bytes of input gave a value of 134 MB. This is #310. It matters to a program that reads a `.env` text that it does not trust.

**What is not proved:** that the error is nil for such a line; what quotes, comments, `export`, escapes and variables give; reading files; `Load`, `Exec`, `Write` and `Marshal`; anything about memory or time.

**How.** The contracts are comments, in a patch over v1.5.1; the code is not changed. The proofs and the patch are in [`corpus/joho-godotenv`](https://github.com/kitproj/go2lean/tree/main/corpus/joho-godotenv) of the go2lean repository. No function is assumed correct without a proof. The proofs trust go2lean's translation and its models of the standard library, `regexp` among them; [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted.

This is a result about one version, v1.5.1, not a guarantee about the package or later versions.

Thank you for the package.
