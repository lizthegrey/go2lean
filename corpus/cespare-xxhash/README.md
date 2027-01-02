# github.com/cespare/xxhash/v2 v2.3.0, with -tags=purego

**The proofs are for the build with `-tags=purego` only** (`goflags.txt`). Without that tag, amd64 and arm64 run assembly (`xxhash_amd64.s`, `xxhash_arm64.s`), and nothing here is about it. Say `purego` in each public sentence about this entry.

The headline theorems, written in [#1537](https://github.com/kitproj/go2lean/pull/1537) before the proofs:

| Theorem, for the `Sum64` of `xxhash_other.go` | Status |
|---|---|
| `Sum64` never panics and always ends, on any `[]byte` | **Proved**: `Sum64_returns` |
| `Sum64(b)` is the XXH64 hash of `b` with seed 0 | **Proved**: `Sum64_eq_xxh64`, and `Sum64_returns` as an equation |

## What is proved

`make corpus` checks these, under the axiom check, with no `//lean:trusted` contract:

- **`Sum64 b = pure (XXH64.xxh64 0 b)`** (`Sum64_returns`), for each slice of bytes: the call returns, with no panic, and its result is `xxh64 0 b`.
- `XXH64.xxh64` is a definition in Lean, at the top of `proofs.lean`, that does not use the Go code. It follows the section "XXH64 Algorithm Description" of the [specification](https://github.com/Cyan4973/xxHash/blob/dev/doc/xxhash_spec.md) step by step.

**A reader must trust that definition**, or compare it with the specification: no proof can show that it says what the text says. The Lean kernel computes it on the 9 test vectors of the package (`TestAll`), 3 of them with a seed, and the build fails if one is wrong.

With only the absence of a panic: `New`, `NewWithSeed`, `Digest.Size`, `Digest.BlockSize`, the round and rotate functions, `Digest.Reset` and `Digest.ResetWithSeed` for a pointer that is not nil, `u64` and `consumeUint64` for at least 8 bytes, `u32` for at least 4, and `appendUint64` for less than 2^62.

## What the proofs do not cover

- **The assembly**, and so the default build on amd64 and arm64.
- **`Digest`**: `Write`, `Sum64`, `Sum`, `MarshalBinary` and `UnmarshalBinary`, and that a `Digest` gives the same hash as `Sum64`. go2lean does not translate the methods that write or read a part of `d.mem` through a second slice.
- **`Sum64String` and `Digest.WriteString`**, which use `unsafe`.
- A hash with a seed: `Sum64` has seed 0. `xxh64` takes a seed, but no Go function is compared with it for another one.
- That XXH64 is a good hash: nothing about collisions.
- The proofs rest on the models of `binary.LittleEndian.Uint64` and `Uint32`, and on the model of the slices, integers and `bits.RotateLeft64`. [docs/trust.md](../../docs/trust.md) says what else is trusted.

## The contracts

`contracts.patch` adds only comments: a `//lean:decreases` on the three loops of `Sum64`, and the conditions above. The contract of `Sum64` says nothing about the result (`//lean:weak`), because the specification is in Lean: `Sum64_eq_xxh64` says it.
