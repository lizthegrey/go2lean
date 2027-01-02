# Draft: report to iancoleman/strcase

A draft for a maintainer of go2lean to post upstream (#255). Agents do not file it. Before filing: search the project's issues, and recheck the pinned version.

---

**Title:** A machine-checked proof about `ToSnake` (v0.3.0)

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on `github.com/iancoleman/strcase` **v0.3.0**, as part of a small corpus of popular modules. We found no bug in the functions that we looked at.

**What is proved**, with the Lean kernel, for a string of at most 2^39 bytes:

- `ToSnake` does not panic, and it ends. This is also proved for the other functions of `snake.go`.
- The result of `ToSnake` has no ASCII capital letter, no space, no `-` and no `.`. Without the separators (space, `_`, `-` and `.`), it is `strings.TrimSpace` of the input with its ASCII capital letters in lower case. So `ToSnake` never loses, adds or moves another character.

**What is not proved:** where the `_` go; anything about `ToCamel` and `ToLowerCamel`; anything about time or memory.

**How.** The contracts are comments, in a patch over v0.3.0; the code is not changed. The proofs and the patch are in [`corpus/iancoleman-strcase`](https://github.com/kitproj/go2lean/tree/main/corpus/iancoleman-strcase) of the go2lean repository. No function is assumed correct without a proof. The proofs trust go2lean's translation and its models of `strings`; [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted.

This is a result about one version, v0.3.0, not a guarantee about the package or later versions.

Thank you for the package.
