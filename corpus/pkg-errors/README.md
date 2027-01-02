# github.com/pkg/errors v0.9.1

The headline theorems, written on [#1630](https://github.com/kitproj/go2lean/issues/1630#issuecomment-8253082850) before the proofs, are about an error that is made like this: take nil, or an error with no `Cause` method, and call `Wrap`, `WithMessage` and `WithStack` on it any number of times, in any order.

| Theorem | Status |
|---|---|
| `Cause` of such an error never panics and always ends | **Proved**: `Cause_root`. It also says what the result is: the error that you started with |
| For such an `err`, `Cause(Wrap(err, message))` and `Cause(err)` are the same error in the model | **Proved**: `Cause_Wrap`, for a message of at most 2^61 bytes and an `err` with a text of at most 2^62 bytes |
| Added during the work: `Wrap(err, message)` is nil exactly if `err` is nil. If not, its text is `message`, then `": "`, then the text of `err` | **Proved**: `Wrap.correct` and `Wrap_root`, for the same sizes. `WithMessage_root` and `WithStack_root` are the same for these functions |

No machine has the memory for texts of these sizes. The limits are there because the model has a panic for a concatenation of 2^63 bytes or more.

**"The same error" is not "the same pointer".** The model has no addresses. Two errors are the same there if they have the same type, the same fields and the same text. So the theorems do not say that `Cause(err) == original` is true in Go, where `==` compares two pointers.

`Cause_chain` puts the theorems together on a small program: the error of `New("a")`, with `WithMessage(…, "b")`, `Wrap(…, "c")` and `WithStack(…)` on it, has the text `c: b: a`, and `Cause` gives the error of `New`.

## `Cause` on other errors

`Cause` calls the `Cause` method of each error until one has no such method. An error type of another package can have a `Cause` method that gives the error itself, and then `Cause` does not end. So no theorem can be true for all errors, and **nothing is proved for an error with a `Cause` method that is not from this package**.

The `//lean:` contract of `Cause` is only about nil, because a contract can't say "an error that this package made". The theorems in `proofs.lean` can.

## What the proofs do not cover

- **What is printed.** Nothing is proved about the `Format` methods, such as the stack trace of `%+v`. go2lean has no model of `fmt.State`. It checks only that these methods end and change nothing but the text, which is a check by the translator and not a theorem.
- **The text of `Errorf`, `Wrapf` and `WithMessagef`.** They call `fmt.Sprintf(format, args...)`, and a proof knows nothing of that text, but that it has at most 2^61 bytes. What is proved is that they don't panic, and when the result is nil. In Go, they do not end if a method of an argument that `fmt` calls, such as `String`, does not end.
- **The stack.** `callers` doesn't panic. Nothing is proved about what is in the stack.
- **`Is` and `As`.** They don't translate. `Unwrap` doesn't panic, and nothing else is proved about it.
- Time and memory. [docs/trust.md](../../docs/trust.md) says what else is trusted.

## The contracts

`contracts.patch` adds only comments, and no function is `//lean:trusted`. 22 of the 32 functions translate. The others are the seven functions that take a `fmt.State`, `Is` and `As`, and the method `StackTrace` of `stack`. `MarshalText` is `//lean:may_panic`, because nothing limits the length of the name of a function in the model.

The module has no `go.mod`, so the corpus script adds one with `go 1.16`. That is the language that Go uses for such a module.

## How the proof works

`Root err r` says that `err` is `r` with calls of the package on it. The loop of `Cause` keeps `Root err r` true, and each step goes to a smaller error. A contract can't have that invariant, so `CauseLoop` is a copy of the model of `Cause` with it, and `CauseLoop_eq` proves that the two are the same.

## Tests

These are not proofs. `run-diff` compared Go and the model on 600 calls, with no difference, but it can't make the inputs of the methods. We also ran both theorems in Go on 300,000 random chains, with about 1 million calls of `Wrap`, `WithMessage` and `WithStack`, and found no counterexample.
