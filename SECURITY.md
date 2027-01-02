# Security

## Report a vulnerability in go2lean

Please report it privately, and not in an issue or a pull request:

1. Open the [Security tab](https://github.com/kitproj/go2lean/security) of this repository.
2. Choose **Report a vulnerability**.

Tell us:

- what somebody could do with it
- the version of go2lean (the tag or the commit) and of Go
- the smallest input or program that shows it, and the commands you ran

We answer in the advisory that GitHub opens for your report.

## What to report privately

The scope is go2lean's own code, its Lean library and its checks. Two examples:

- Running go2lean on somebody else's code runs commands, or reads or writes files, that it should not.
- A person can make `go2lean check` accept a false proof on purpose, to hide a problem from somebody who relies on that check.

## What to report in public

A translation that lets Lean prove something false about ordinary Go code is a bug that we fix first, and we track these in the open. File an [issue](https://github.com/kitproj/go2lean/issues) with a title that starts with "Unsound:". [docs/trust.md](docs/trust.md) and the README list the gaps that we know.

If you are not sure which of the two it is, report it privately.

## Vulnerabilities in other projects

If you find a vulnerability in another project while you use go2lean, report it to that project, through its own process. We do the same.
