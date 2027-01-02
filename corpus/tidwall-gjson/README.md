# github.com/tidwall/gjson v1.21.3

The headline theorems, written in [#1631](https://github.com/kitproj/go2lean/pull/1631) before the proofs:

| Theorem | Status |
|---|---|
| `ValidBytes(json)` does not panic and always ends, for an input of at most 1 MB (2^20 bytes) | **Proved** |
| For the same inputs, `ValidBytes(json)` is true if and only if `json` is a JSON text by the grammar of RFC 8259 | **Proved** |

One Lean theorem, `ValidBytes_iff`, says both.

## What is proved

`make corpus` checks these, under the axiom check, with no `//lean:trusted` contract:

- **`ValidBytes_iff`**: for each input of at most 2^20 bytes, the call returns, and it gives true exactly for the inputs that `JSON.Text` accepts.
- The contracts of the 30 functions that go2lean translates, and of six function literals. Five of these are the arguments of `ForEach` in `modReverse`, `modKeys`, `modValues` and `modGroup`; those four functions are not translated. They say that the function does not panic and that it ends, under the `//lean:requires` lines in `contracts.patch`. For the checker (`validpayload`, `validany`, `validobject`, `validarray` and the functions that they call), one of these lines is the length of 1 MB.

## The grammar

`JSON.Text` in `proofs.lean` is an inductive definition that does not use the Go code. **The theorem is worth what this definition is worth**, so compare it with [RFC 8259](https://www.rfc-editor.org/rfc/rfc8259). It has the rules of the RFC for white space, literals, numbers, strings, arrays and objects. These points are easy to miss:

- **Strings are bytes.** Each byte from 0x80 on is accepted, so a string need not be valid UTF-8. The RFC asks for UTF-8. `encoding/json.Valid` does not check it either.
- An escape such as `\ud800`, which is half of a pair, is accepted, as in the RFC.
- An object can have the same key twice, as in the RFC.
- There is no limit on the size of a number.

After the definition, `proofs.lean` has some short texts that Lean accepts or refuses, to check the definition itself.

## What the proofs do not cover

- **`Valid`.** It runs the same checker on the bytes of a string, but it gets them with `unsafe` (`stringBytes`), which go2lean refuses. Nothing here is proved about `Valid`.
- **`Get`, `Parse`, `GetMany`, `ForEach`** and the path language: 81 of the 111 functions are not translated.
- **An input of more than 1 MB.**
- **Time and memory.** [docs/trust.md](../../docs/trust.md) has the general limits, "The depth of a recursion" among them, and says what else is trusted.

## Tests

These are not proofs. `probes.txt` has 34 inputs, and Go and the Lean model give the same result on each. Before the proofs we compared `Valid` with `encoding/json.Valid` on 6 million random inputs, 1.37 million of them valid, and found no difference.

## The contracts

`contracts.patch` adds only comments. It is not in the format of `gofmt`, which would add empty lines before some of the comments, and the corpus permits only comment lines.
