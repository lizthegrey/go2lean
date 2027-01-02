# github.com/hashicorp/golang-lru v2.0.7, the type `Cache`

`Cache` is the cache that most programs use: the package at the root of the module, which many goroutines can share. It is an LRU cache of the package `simplelru` with a lock around it. [`corpus/golang-lru`](../golang-lru/README.md) has the theorems about `simplelru` itself.

The theorems are for a cache that `New(size)` made, so one with no callback, and a size from 1 to 2^62 - 1:

| Theorem | In `proofs.lean` |
|---|---|
| `New(size)` gives an empty cache of that size and no error | `New_ok` |
| **One call.** If a call finds a correct LRU cache under the lock, it does not panic, it returns what an LRU cache with these contents returns, and it leaves a correct one | `method_ok`, and `Contains_method_ok` for `Contains` |
| **All the calls, of any number of goroutines.** In the order in which the calls get the lock, each one returns what it returns on one LRU cache that does them one after the other | `history_ok` |
| The cache never has more entries than its size | `Holds.bound` |

They are about `Add`, `Get`, `Contains`, `Peek`, `ContainsOrAdd`, `Remove`, `RemoveOldest`, `GetOldest`, `Keys`, `Values` and `Len`. `history_ok` has all of them but `Contains`.

`Method.result` and `Call.result` in `proofs.lean` say what an LRU cache does, on a list of pairs with the newest first. Read them to see what the theorems say of each method.

## The condition on the lock

**The proof does not show that the lock works.** In the model, everything that the cache holds is unknown after a `Lock` or an `RLock`, because another goroutine can have changed it. So `history_ok` has a condition: each call finds the cache as the call before it left it. "The cache" is the fields of `Cache`, its list, and the entries in the list (`SameCache`). The rest of the memory can change, also the entries of other caches. In Go the mutex gives this condition, if all the code that touches the contents has the lock. Nothing here checks that.

The condition can hold. If a lock gives back what was there, as it does when no other goroutine has the cache, each list of calls after `New` has such a history: `New_history_exists`. That a lock does so is a hypothesis of that theorem, because the model says nothing about what a lock finds. A second cache that is made directly after the first one does not break the condition: `New_same`. We did not prove the same for a `New` at a later time, or for the methods of a second cache.

It also follows that `Get` need not give what the same goroutine added before. Another goroutine can have removed it.

## What the proofs do not cover

- **`Purge`, `PeekOrAdd` and `Resize`.** go2lean does not translate them yet. A program that calls them is not one of the histories of `history_ok`.
- **A cache with a callback**, from `NewWithEvict`. go2lean knows nothing of the state after it calls a function that it does not know.
- **`TwoQueueCache` and the package `expirable`.**
- **A deadlock**, and that a call ends when it waits for the lock.
- **Keys with a float or an interface in them.** In the model, each key is equal to itself, and a comparison never panics. In Go a NaN is not equal to itself, and `==` of two interfaces can panic.
- **A size of 2^62 or more**, and time and memory. [docs/trust.md](../../docs/trust.md) says what else is trusted.

## The contracts

`contracts.patch` adds only comments, and no function is `//lean:trusted`. The contracts themselves say little: a method does not get a nil `*Cache`, and can panic. That no call panics is in `method_ok`, as it needs to know what the call finds.

The model has copies of the functions of `simplelru` and `internal` that `Cache` needs, so the proofs are about that code too. It also has `NewWithEvictNil`, which is `NewWithEvict` for the call `NewWithEvict(size, nil)` in `New` ([the rules](../../docs/subset.md)).

## How the proof works

Most of the file is the proof of `corpus/golang-lru` with other names, because the model of this package has its own copy of `simplelru`. The part about the lock is at the end, from "The cache with a lock".

## Tests

These are not proofs. `run-diff` can't call the functions, because they are generic and get a pointer. So we compared `Method.result` with the real `Cache` once: 60 random runs of 40 calls, in one goroutine, gave the same results.
