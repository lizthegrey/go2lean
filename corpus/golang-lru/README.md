# github.com/hashicorp/golang-lru v2.0.7, the package `simplelru`

`simplelru` is the cache itself, for one goroutine. The package at the root of the module puts a lock around it, and [`corpus/golang-lru-cache`](../golang-lru-cache/README.md) has the theorems about that one. Nothing is proved about `expirable`.

The headline theorems, written in [#1847](https://github.com/kitproj/go2lean/issues/1847) before the proofs. They are about a cache that `NewLRU(size, nil)` made, and then any calls of `Add`, `Get`, `Contains`, `Peek`, `Remove`, `RemoveOldest`, `GetOldest`, `Keys`, `Values`, `Len` and `Resize`, one after the other:

| Theorem | Status |
|---|---|
| It is safe and bounded: no call panics, each call ends, and the cache has at most `size` pairs | **Proved** for sizes from 1 to 2^62 - 1, also in `Resize`: `simplelru_ok` |
| It is an LRU cache: each call returns what it returns on a list of pairs, the newest first. `Get` moves its pair to the front. `Add` puts the pair at the front, without the old pair of that key, and drops the last pair if there are more than `size` | **Proved** for the same sizes: `simplelru_ok` |

`Call.result` in `proofs.lean` is the cache on a list. Read it to see what the second theorem says of each method.

## What the proofs do not cover

- **`Purge`.** It deletes entries in a `range` over the same map, and go2lean does not translate that.
- **A cache with a callback.** The theorems are for `onEvict == nil`. go2lean knows nothing of the state after it calls a function that it does not know.
- **More than one goroutine.**
- **A size of 2^62 or more.** No cache has so many entries, but the theorem needs the limit.
- **`Resize` to 0 or to a negative size.** The library accepts it, and the cache is then not one with a bound: `Resize(-1)` of a cache with 2 entries returns 3.
- **Two caches at once.** The theorems are about the calls of one cache. They do not say that a call of another cache between them changes nothing.
- **Keys with a float or an interface in them.** In the model, each key is equal to itself, and a comparison never panics. In Go a NaN is not equal to itself, and `==` of two interfaces can panic.
- Time and memory. [docs/trust.md](../../docs/trust.md) says what else is trusted.

## The contracts

`contracts.patch` adds only comments, and no function is `//lean:trusted`. 14 of the 15 functions of `simplelru` translate, all but `Purge`. The interface `LRUCache` does not translate either.

`simplelru` uses the linked list of the package `internal`. go2lean gives it a copy of the 13 functions of that list, so the proofs are about that code too ([the rules](../../docs/subset.md#the-nodes-of-another-package)).

The contracts say that a method does not get a nil `*LRU`, and let it panic. That no call panics is in the headline theorem, as it needs to know how the cache was made.

## How the proof works

`Inv` says what holds between two calls: the nodes of the list are a ring from the root, in the order of the cache, each once. The map has each node under its key, and nothing else. `Inv` is proved for `NewLRU`, and for each method that it holds after the call if it held before. The two loops over the list, in `Keys` and `Values`, are an induction over the nodes that are left.

## Tests

These are not proofs. `run-diff` can't call the functions, because they are generic and get a pointer to a list. So we compared `Call.result` with the real library once: 40 random runs of 30 calls gave the same results.
