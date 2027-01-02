# Draft: report to hashicorp/go-version

A draft for a maintainer of go2lean to post upstream (#255). Agents do not file it. The bugs are in [#1644](https://github.com/kitproj/go2lean/issues/1644), with a reproducer: post that first, and link it here. Before filing: read hashicorp/go-version#61, which is probably a part of it, search the project's issues, and recheck the pinned version.

---

**Title:** A machine-checked proof about `Compare` (v1.9.0), and where it is not an order

Hello. We are the authors of [go2lean](https://github.com/kitproj/go2lean), which translates Go into the Lean 4 proof assistant and proves contracts written as `//lean:` comments. We ran it on `github.com/hashicorp/go-version` **v1.9.0**, as part of a small corpus of popular modules.

**What we found.** `Compare` is not an order for all versions that `NewVersion` accepts. For example, `1.0.0-a` < `1.0.0-a.1` < `1.0.0-a.b` < `1.0.0-a`. So the result of a sort can depend on the order of the input. The issue that we link has two more kinds of example.

**What is proved**, with the Lean kernel:

- For two versions that are not nil, `Compare` does not panic, it ends, and it gives -1, 0 or 1 (for at most 2^56 segments, and 2^60 bytes of prerelease and of metadata).
- `Compare` is a total order on the versions with the same number of segments, no negative segment, and no prerelease or one whose first part is a number or starts with a letter and whose other parts are numbers, such as `rc1` or `beta.2`. A number has no leading zero and is below 2^63. The result is 0 only for the same segments and the same prerelease.

**What is not proved:** anything about `NewVersion`, `NewSemver` or the constraints; that the order is the one of SemVer; anything about time or memory.

**How.** The contracts are comments, in a patch over v1.9.0; the code is not changed. The proofs and the patch are in [`corpus/hashicorp-go-version`](https://github.com/kitproj/go2lean/tree/main/corpus/hashicorp-go-version) of the go2lean repository. No function is assumed correct without a proof. The proofs trust go2lean's translation and its models of `strconv` and `strings`; [docs/trust.md](https://github.com/kitproj/go2lean/blob/main/docs/trust.md) lists what is trusted.

This is a result about one version, v1.9.0, not a guarantee about the package or later versions.

Thank you for the package.
