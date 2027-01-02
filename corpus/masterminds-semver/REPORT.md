# Draft: report to Masterminds/semver

A draft for a maintainer of go2lean to post upstream (#255). Not filed. Before filing: search the project's issues for each item and link what is there (not done yet for item 1), and recheck the pinned version.

The order of versions (item 2) is reported upstream: [Masterminds/semver#338](https://github.com/Masterminds/semver/issues/338). Changes that are already proposed there: [#331](https://github.com/Masterminds/semver/pull/331), [#315](https://github.com/Masterminds/semver/pull/315), [#323](https://github.com/Masterminds/semver/pull/323), [#326](https://github.com/Masterminds/semver/pull/326). Read them before filing item 1.

---

**Title:** `Compare` orders numeric prerelease identifiers of 2^64 or more as text (v3.5.0)

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on `github.com/Masterminds/semver/v3` **v3.5.0** as part of a small corpus of popular modules. We proved that `NewVersion` does not panic on any string, and that `Compare` is a total order on the versions that it returns. On the way we found one difference from the SemVer specification, and one case that you may want to document.

**1. Large numeric identifiers.** SemVer 2.0.0, item 11, compares identifiers of only digits numerically. `comparePrePart` reads them with `strconv.ParseUint(…, 10, 64)`, and treats one that does not fit as text:

```go
a := semver.MustParse("1.0.0-100000000000000000000") // 10^20
b := semver.MustParse("1.0.0-99999999999999999999")  // 10^20 - 1
fmt.Println(a.Compare(b)) // -1; the specification gives 1
```

Such an identifier also has a higher precedence than each smaller number, which is right, and is compared as text with an identifier that has letters: the specification puts the number first, and `Compare` can put it last. The order is still a total order, so sorting works; it is only not the order of the specification. For identifiers with no leading zero, comparing the lengths and then the text would give the numeric order.

**2. Versions that `New` makes.** `New` documents that it does not validate. With a prerelease that has a leading zero, `Compare` is then not an order:

```go
a := semver.New(1, 0, 0, "1", "")
b := semver.New(1, 0, 0, "01", "")
fmt.Println(a.Compare(b), b.Compare(a)) // -1 -1
```

`NewVersion`, `StrictNewVersion` and `SetPrerelease` reject `01`, so this needs `New`. A line in its comment may be enough.

**What is proved**, with the Lean kernel:

- `NewVersion(s)` does not panic, for any string `s`, with `CoerceNewVersion` at its default value.
- `Compare` is a total order on versions whose prerelease is empty or accepted by `validatePrerelease`, which includes each version that `NewVersion` returns: the result is -1, 0 or 1, it changes its sign when the versions change places, and "less than or equal" is transitive.

**How.** The contracts are comments, in a patch over v3.5.0; the code is not changed. The proofs and the patch are in [`corpus/masterminds-semver`](https://github.com/kitproj/go2lean/tree/main/corpus/masterminds-semver) of the go2lean repository. No function is assumed correct without a proof. The proofs trust go2lean's translation and its models of the standard library, `regexp` included; [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted.

This is a result about one version, v3.5.0, not a guarantee about the package or later versions.

Thank you for the package.
