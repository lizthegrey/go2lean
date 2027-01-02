#!/usr/bin/env bash
# Run `go2lean gen` on the examples and test inputs of a tree, and write one
# line for each package: "dir<TAB>accepted|rejected<TAB>message". Run it with
# the go2lean of main and with that of the PR, on two copies of the PR's tree,
# and diff the two files: see the behaviour report in SKILL.md.
#
# Usage: verdicts.sh <go2lean> <tree> <out.tsv> [dir ...]
#   dir: only the packages under these directories of the tree
#        (default: the examples and each testdata/)
#
# gen writes into <tree>, so <tree> must be a scratch copy (git archive), not a
# checkout, and two runs must not share one. One package takes about a second,
# and several on a busy machine. It needs Go, not Lean.
set -euo pipefail

bin=$(realpath "$1")
tree=$(realpath "$2")
out=$(realpath "$3")
shift 3
if [ -e "$tree/.git" ]; then
	echo "verdicts.sh: $tree is a checkout, and gen would write into it" >&2
	exit 1
fi
cd "$tree"
if [ $# -eq 0 ]; then
	set -- examples cmd/go2lean/testdata internal/*/testdata
fi

find "$@" -name '*.go' ! -name '*_test.go' -printf '%h\n' | sort -u > "$out.dirs"
while read -r d; do
	# A package in a nested module has no lakefile.toml, so gen cannot run
	# there. Its Go test covers it.
	p=$d
	while [ "$p" != . ] && [ ! -e "$p/go.mod" ]; do p=$(dirname "$p"); done
	if [ "$p" != . ]; then continue; fi
	verdict=accepted
	msg=$("$bin" gen "./$d" 2>&1 < /dev/null) || verdict=rejected
	if [ "$verdict" = accepted ]; then msg=; fi
	printf '%s\t%s\t%s\n' "$d" "$verdict" "$(printf %s "${msg//"$tree/"/}" | tr '\n\t' '| ')"
done < "$out.dirs" > "$out"
rm -f "$out.dirs"
