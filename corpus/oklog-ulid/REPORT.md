# Draft: report to oklog/ulid

A draft for a maintainer of go2lean to post upstream (#255). Agents do not file it. Before filing: search the project's issues, and recheck the pinned version.

---

**Title:** A machine-checked proof about `UnmarshalText` and `String` (v2.1.2)

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on `github.com/oklog/ulid/v2` **v2.1.2**, as part of a small corpus of popular modules. We found no bug in the functions that we looked at.

**What is proved**, with the Lean kernel:

- `UnmarshalText` does not panic, and it ends, for each input and each receiver that is not nil.
- `UnmarshalText` gives back each ULID that `String` writes, with a nil error.

**What is not proved:** which other texts `UnmarshalText` accepts; anything about `New`, `Make` or the entropy sources; anything about time or memory.

**A remark on `Parse`.** Our proofs don't cover it. `return id, parse([]byte(ulid), false, &id)` reads `id` in the statement in which the call writes it, and the Go spec doesn't give an order for the two ("Order of evaluation"). It works with the `gc` compiler. Two statements would not depend on that:

```go
err = parse([]byte(ulid), false, &id)
return id, err
```

**How.** The contracts are comments, in a patch over v2.1.2; the code is not changed. The proofs and the patch are in [`corpus/oklog-ulid`](https://github.com/kitproj/go2lean/tree/main/corpus/oklog-ulid) of the go2lean repository. No function is assumed correct without a proof. The proofs trust go2lean's translation; [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted.

This is a result about one version, v2.1.2, not a guarantee about the package or later versions.

Thank you for the package.
