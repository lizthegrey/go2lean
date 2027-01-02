# Draft: report to cespare/xxhash

A draft for a maintainer of go2lean to post upstream (#255). Not filed. Before filing: search the project's issues, and recheck the pinned version.

---

**Title:** A machine-checked proof that the pure Go `Sum64` is XXH64 (v2.3.0, `purego`)

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on `github.com/cespare/xxhash/v2` **v2.3.0**, built with **`-tags=purego`**, as part of a small corpus of popular modules. We found no bug.

**What is proved**, with the Lean kernel, about the `Sum64` of `xxhash_other.go`:

- `Sum64(b)` does not panic, for any `b`.
- `Sum64(b)` is the XXH64 hash of `b` with seed 0. The hash is a definition in Lean that we wrote and compared with the text of the XXH64 specification. It gives the values of your `TestAll`.

**What is not proved:** anything about the assembly for amd64 and arm64, which is what most users run; `Digest`; `Sum64String` and `WriteString`.

**How.** The contracts are comments, in a patch over v2.3.0; the code is not changed. The proofs and the patch are in [`corpus/cespare-xxhash`](https://github.com/kitproj/go2lean/tree/main/corpus/cespare-xxhash) of the go2lean repository. No function is assumed correct without a proof. The proofs trust go2lean's translation and its models of the standard library; [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted.

This is a result about one version, v2.3.0, not a guarantee about the package or later versions.

Thank you for the package.
