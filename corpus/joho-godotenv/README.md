# github.com/joho/godotenv v1.5.1

The headline theorems, written in [#1538](https://github.com/kitproj/go2lean/pull/1538) before the proofs:

| Theorem | Status |
|---|---|
| `UnmarshalBytes` never panics and always ends, on any input | **Proved for up to 2^60 bytes, with one exception**: `UnmarshalBytes_returns`. The exception is a value of 2^63 bytes or more, which only an input with a `$` or a `\` can ask for |
| A simple line is read as it is written: `UnmarshalBytes(K + "=" + V + "\n")` gives the map with only `K: V` | **Proved for the map**: `UnmarshalBytes_line`. It says nothing about the error that comes with the map |

## What is proved

`make corpus` checks these, under the axiom check, with no `//lean:trusted` contract:

- **`UnmarshalBytes_returns`**: for each input of at most 2^60 bytes, the call ends. It returns a map that is not nil, and an error or no error. The one other outcome is that it stops because the text of a value would have 2^63 bytes or more, and then the input has a `$` or a `\`. There is no index out of range, no write to a nil map and no endless loop.
- **`UnmarshalBytes_line`**: `K` is not empty and has only `A-Z`, `a-z`, `0-9`, `_` and `.`. `V` is not empty and has only visible ASCII characters (33 to 126) other than `"`, `#`, `$` and `'`. Then the call returns, and the map has one key, `K`, with the value `V`.
- The contracts of `Unmarshal`, `UnmarshalBytes` and `parseBytes`: no panic at all, for an input of at most 2^60 bytes with no `$` and no `\`.
- `expandVariables` does not change a text without a `$`, and `expandEscapes` does not change a text without a `\`.

## The exception: the size of a value

A value can use the values before it, so each line can double the size:

```
A=xxxxxxxxxx
B=$A$A
C=$B$B
```

There is no limit. In our test, an input of 295 bytes gave a value of 134 MB. A real program runs out of memory a long time before 2^63 bytes, and **no theorem here says that memory is enough**: the model has no memory limit. So "never panics" must not be said about this package without this exception.

This was reported upstream in [joho/godotenv#310](https://github.com/joho/godotenv/issues/310), with a proposed fix. There is no answer yet.

## What the proofs do not cover

- **The error of a simple line.** Go returns no error. `parseBytes` finds the end of the input with `cutset == nil`, and the model does not know if an empty slice is nil, so the theorem claims only the map.
- **Quotes, comments, `export`, `\r\n`, escapes and variables**, other than that the call ends as above. The value that they give is not specified. `probes.txt` and `run-diff` compare some of them with Go: that is a test, not a proof.
- **Reading back what `Marshal` writes.** It is false for some values, such as one that ends in `\` ([#759](https://github.com/kitproj/go2lean/issues/759)).
- **An input that is not a simple line**: which inputs are accepted, and which error an input gives.
- **Files and the environment**: `Load`, `Overload`, `Read`, `Parse`, `Exec`, `Write` and `Marshal`.
- The time and the memory that a call uses.
- The proofs rest on the models of `regexp`, `unicode`, `bytes`, `strings` and maps. The model of `regexp` assumes that its matcher has enough steps. [docs/trust.md](../../docs/trust.md) says what else is trusted.

## The contracts

`contracts.patch` adds only comments. The theorems above are in `proofs.lean` and say more than the contracts: a contract cannot say "it panics only for this reason" of a function that reaches a recursive one ([#797](https://github.com/kitproj/go2lean/issues/797)), so the contracts exclude `$` and `\` instead.
