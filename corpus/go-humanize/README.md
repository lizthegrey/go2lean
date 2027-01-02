# github.com/dustin/go-humanize v1.1.0

The headline theorems. #255 names them, and [#1517](https://github.com/kitproj/go2lean/pull/1517) states them in full. The first proved with the default tactic before that text was written, in a trial of the translation; the second was written before its proof.

| Theorem | Status |
|---|---|
| `ParseBytes` never panics, on any string of at most 2^60 bytes | **Proved**: `ParseBytes.correct` |
| `ParseBytes` round-trips on whole units | **Proved**: `parseBytes_whole` |

## What is proved

`make corpus` checks these, under the axiom check, with no `//lean:trusted` contract:

- **`ParseBytes` never panics and always ends**, on any string of at most 2^60 bytes. The bound is there because the model of `strings.ToLower` needs one. No machine has a longer string. This theorem says nothing about the result.
- **`ParseBytes` round-trips on whole units.** Take any `uint64` value `n`, and a unit name that stands for `m` bytes. The input is the decimal text of `n`, then nothing or one space, then the name. Then `ParseBytes` returns:
  - `n*m` and a nil error, if `n*m` is less than 2^64;
  - 0 and the error `too large`, if it is not.

  The names are the list `units` in `proofs.lean`: the 26 names of the package's table (`units_table` proves that none is missing), and the 13 names that `Bytes` and `IBytes` print, such as `kB` and `MiB`.

The second theorem needs no fact about a float. `ParseBytes` calls `strconv.ParseFloat` first, but on a whole number it uses only its error. The model knows that this error is nil for 1 to 20 decimal digits, and a `uint64` has at most 20.

With only the default contract (the function does not panic): `logn`, `stripTrailingDigits`, `ParseComma`, `ParseCommaf` and `Ordinal`.

## What the proofs do not cover

- A number with a decimal point (`1.5 MB`), a comma (`1,234 kB`) or leading zeros, more than one space, spaces before the number, and other capital forms (`Mb`): only that there is no panic.
- `Bytes` and `IBytes`. They use `math.Log` and format a float, and the model knows neither value. `ParseBytes(Bytes(n)) == n` is false in Go too, because `Bytes` rounds.
- The rest of the package: big numbers, `Comma`, `FormatFloat`, SI units and relative times.
- The proofs rest on the models of the standard library that the axiom check lists, such as `strconv.ParseFloat`, `strconv.ParseUint`, `strings.ToLower` and `unicode.IsDigit`. [docs/trust.md](../../docs/trust.md) says what else is trusted.

## Go and Lean on the same inputs

**`make corpus` compares no result of `ParseBytes`.** Each call reaches `strconv.ParseFloat`, whose value the model does not know, so `run-diff` and `refute` count each result as unknown, also where the float does not matter. That is why the 23 probes are "not compared". `run-diff` made 240 calls: 0 differ, and 120 have a result that the model does not know.

So when this entry was made, the value and the "is the error nil" of 1,201 inputs without a decimal point were compared by hand:

- The 1,170 whole numbers (15 values, from 0 to 2^64-1, with each of the 39 names, with and without a space) all agreed.
- Of the 31 other inputs (commas, spaces, wrong names, bytes that are not ASCII), 28 agreed.
- Three reach the unknown value or error of `ParseFloat`, so the model gives no answer to compare: `""`, `"MB"` and `"18446744073709551616"`. No theorem here says what they return.

`make corpus` does not repeat that.

## The contracts

`contracts.patch` adds only comments. On `ParseBytes`: the bound on the length, an invariant on its loop, and `//lean:weak`, because the contract promises only that there is no panic. On `CustomRelTime`: the list of magnitudes is not empty and no `DivBy` in it is 0, as Go panics then, and an invariant on its loop. The round trip is a theorem in `proofs.lean`, not a contract: a contract cannot say "the decimal text of `n`".

## What is left

`gen` translates 7 of 37 functions. `needs -all` lists 11 library functions with no model (14 places) and 3 kinds of construct (32 places). Ten more loops need a `//lean:decreases` comment.
