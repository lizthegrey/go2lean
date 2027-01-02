# Draft: report to hashicorp/golang-lru

A draft for a maintainer of go2lean to post upstream (#255), in place of the one in [`corpus/golang-lru`](../golang-lru/REPORT.md). Agents do not file it. Before filing: search the project's issues, and recheck the pinned version.

---

**Title:** A machine-checked proof that `Cache` does what an LRU cache does (v2.0.7)

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on `github.com/hashicorp/golang-lru/v2` **v2.0.7**, as part of a small corpus of popular modules. We found no bug in the functions that we looked at.

**What is proved**, with the Lean kernel, for a `Cache` from `New(size)` with a size from 1 to 2^62 - 1, and keys with no float and no interface in them:

- Take the calls of `Add`, `Get`, `Peek`, `ContainsOrAdd`, `Remove`, `RemoveOldest`, `GetOldest`, `Keys`, `Values` and `Len` of any number of goroutines, in the order in which they get the lock. Each one returns what it returns on an LRU cache that does them one after the other. `Contains` is right for the contents that it finds.
- None of these calls panics.
- The cache never has more entries than its size.

The proof includes `simplelru` and the linked list in `internal/list.go`.

**What is assumed:** that a call finds under the lock what the call before it left. That is what the mutex is for, and we did not prove it.

**What is not proved:** anything about `Purge`, `PeekOrAdd`, `Resize`, a cache with an eviction callback, `TwoQueueCache`, `expirable`, deadlocks, or time and memory.

**How.** The contracts are comments, in a patch over v2.0.7; the code is not changed. The proofs and the patch are in [`corpus/golang-lru-cache`](https://github.com/kitproj/go2lean/tree/main/corpus/golang-lru-cache) of the go2lean repository. No function is assumed correct without a proof. The proofs trust go2lean's translation; [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted.

This is a result about one version, v2.0.7, not a guarantee about the package or later versions.

Thank you for the package.
