# github.com/iancoleman/strcase v0.3.0

The headline theorems, written in [#1672](https://github.com/kitproj/go2lean/pull/1672) before the proofs. They are for a string `s` of at most 2^39 bytes (512 GiB):

| Theorem | Status |
|---|---|
| `ToSnake(s)` never panics and always ends | **Proved**: `ToSnake_returns` |
| `ToSnake` changes only the case and the separators | **Proved**: `ToSnake_changes` |

## The second theorem

The separators are the space, `_`, `-` and `.`. With `r = ToSnake(s)`:

- `r` has no ASCII capital letter, no space, no `-` and no `.`;
- `r` without its separators is `strings.TrimSpace(s)` without its separators, with its ASCII capital letters in lower case. So no other byte is lost, added or moved.

`isSep`, `low` and `core` in `proofs.lean` say this, in three lines.

## What the proofs do not cover

- **Where the `_` go.** The theorem permits `test_case` and also `t_estcase` for `testCase`. It does not say that the result is what a reader calls snake case.
- **A letter that is not ASCII.** `ToSnake` does not change its case: `É` stays `É`. The theorem says that these bytes stay the same.
- **White space inside the string**, other than the space: a tab stays a tab.
- **`ToCamel` and `ToLowerCamel`.** They have no contract, and nothing is proved about them.
- **A string of more than 2^39 bytes.** `ToSnake` calls `Grow(len(s) + 2)` on a `strings.Builder`, which panics when Go can't get the memory. The model panics from 2^40 bytes.
- Time and memory. [docs/trust.md](../../docs/trust.md) says what else is trusted.

## The contracts

`contracts.patch` adds only comments. No function is `//lean:trusted`. For the same sizes, the contracts of the other functions of `snake.go` (`ToSnakeWithIgnore`, `ToScreamingSnake`, `ToKebab`, `ToScreamingKebab`, `ToDelimited` and `ToScreamingDelimited`) say that they never panic and always end, and nothing about the result.

## Tests

These are not proofs. `probes.txt` has 21 inputs, and Go and the Lean model give the same result on each. Before the proofs we tested both theorems in Go, on each string of up to four symbols from an alphabet of 24, and on 3 million longer random strings, and found no counterexample.
