# Draft: report to hashicorp/golang-lru

A draft for a maintainer of go2lean to post upstream (#255). Agents do not file it. Before filing: search the project's issues, and recheck the pinned version.

---

**Title:** A machine-checked proof that `simplelru` is an LRU cache (v2.0.7)

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on the package `simplelru` of `github.com/hashicorp/golang-lru/v2` **v2.0.7**, as part of a small corpus of popular modules. We found no bug in the functions that we looked at.

**What is proved**, with the Lean kernel, for a cache from `NewLRU(size, nil)` with a size from 1 to 2^62 - 1, used by one goroutine, and keys with no float and no interface in them:

- No sequence of calls of `Add`, `Get`, `Contains`, `Peek`, `Remove`, `RemoveOldest`, `GetOldest`, `Keys`, `Values`, `Len` and `Resize` panics, and each call ends.
- The cache never has more entries than its size.
- Each call returns what it returns on an LRU cache, written as a list of pairs.

The proof includes the linked list in `internal/list.go`.

**What is not proved:** anything about `Purge`, a cache with an eviction callback, the thread-safe caches of the root package, `expirable`, or time and memory.

**How.** The contracts are comments, in a patch over v2.0.7; the code is not changed. The proofs and the patch are in [`corpus/golang-lru`](https://github.com/kitproj/go2lean/tree/main/corpus/golang-lru) of the go2lean repository. No function is assumed correct without a proof. The proofs trust go2lean's translation; [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted.

This is a result about one version, v2.0.7, not a guarantee about the package or later versions.

Thank you for the package.
