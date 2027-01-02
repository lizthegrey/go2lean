# github.com/oklog/ulid v2.1.2

The headline theorems, written in [#1683](https://github.com/kitproj/go2lean/pull/1683) before the proofs:

| Theorem | Status |
|---|---|
| `id.UnmarshalText(v)` never panics and always ends, for each `v` and each `id` that is not nil | **Proved**: `UnmarshalText_returns` |
| `UnmarshalText` gives back each ULID that `String` writes: for each ULID `u`, `id.UnmarshalText([]byte(u.String()))` returns a nil error, and `id` is then `u` | **Proved**: `UnmarshalText_String` |

There is no limit on the size of `v`. A ULID is a `[16]byte`; the model has it as a slice, so the theorems say `id.size = 16`.

## `Parse` is not covered

`Parse` and `UnmarshalText` call the same function, `parse`, and the proofs are about it. But `Parse` is this one line:

```go
return id, parse([]byte(ulid), false, &id)
```

It reads `id` in the statement in which the call writes it, and the Go spec doesn't say which comes first. The `gc` compiler reads `id` last (we ran Go 1.24.11 and 1.27.5), so `Parse` works. That is what one compiler does, and not what the language promises. go2lean refuses such code ([docs/subset.md](../../docs/subset.md), "Order of evaluation"), so **nothing is proved about `Parse`, `ParseStrict` or `MustParse`**.

go2lean refuses `MarshalText` too, for the same construct. There the order makes no difference, because the call writes the bytes of a slice and not the variable. So this is a limit of go2lean.

## What the proofs do not cover

- **Which other texts `UnmarshalText` accepts.** It doesn't check the characters: a text of 26 bytes with a character that is not in the alphabet can give a nil error and some ULID. The documentation of the library says so.
- **The functions that make a ULID** (`New`, `Make` and the entropy sources), and that ULIDs are unique or in order.
- **A `v` that shares memory with `*id`.** In the model they are separate.
- Time and memory. [docs/trust.md](../../docs/trust.md) says what else is trusted.

## The contracts

`contracts.patch` adds only comments, and no function is `//lean:trusted`. 20 of the 40 functions translate. The contracts of the others that translate say that they don't panic, under their `//lean:requires` lines.

## How the proof works

`parse` and `MarshalTextTo` have no loop. The proof shows that each one is equal to one expression (`decode` and `encode`), and that `decode` undoes `encode`, one byte after the other.

## Tests

These are not proofs. `run-diff` can't call `UnmarshalText`, because it can't make a `*ULID`. So we compared Go and the Lean model once, by hand, on 4,000 texts: the ULID, the error and the text of `String` were the same. 1,796 gave a nil error, 385 `ErrDataSize` and 1,819 `ErrOverflow`. Before the proofs we tested both theorems in Go, on 5 million random ULIDs and 3 million random texts, and found no counterexample.
