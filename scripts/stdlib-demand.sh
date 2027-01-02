#!/usr/bin/env bash
# What stops the headline functions of the popular libraries (#1646).
#
# For each function of corpus/demand/headlines.tsv, this runs `go2lean needs`
# on a copy of the module in which only that function has a contract, so needs
# reports only what the function reaches. It writes, in corpus/demand/:
#   blockers.tsv  one row for each headline function and each function or type
#                 of the standard library that it needs and that has no model
#   ranking.md    the functions and types of the standard library with no
#                 model, by the headline functions that they block, next to
#                 their rank in the survey of all the code
#
# Usage, from anywhere in the checkout:
#   scripts/stdlib-demand.sh [RAW_DIR]
# With RAW_DIR, the JSON and the stderr of each run are kept there, and the
# output of scripts/needs-survey.sh in RAW_DIR/survey. If RAW_DIR/survey is
# there already, it is used again: delete it after a change of the translator.
#
# Needs go, jq and the network (go mod download). It proves nothing about these
# modules. The output is sorted, and does not depend on the order of the rows.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
demand=$root/corpus/demand
export GOTOOLCHAIN=go1.24.11 GOMAXPROCS=2 GOWORK=off LC_ALL=C

command -v jq >/dev/null || { echo "stdlib-demand: jq is required" >&2; exit 2; }

work=$(mktemp -d)
trap 'chmod -R u+w "$work" 2>/dev/null; rm -rf "$work"' EXIT
raw=${1:-$work/raw}
mkdir -p "$raw"
raw=$(cd "$raw" && pwd)

(cd "$root" && go build -o "$work/go2lean" ./cmd/go2lean)

# mark DIR FUNCTION: put a contract on the function (F, or T.M for a method of
# T or *T) and print the number of functions that got it.
mark() {
	local dir=$1 recv="" name=$2 re f n total=0
	case "$name" in *.*) recv=${name%%.*}; name=${name#*.} ;; esac
	if [ -n "$recv" ]; then
		re="^func \\(([A-Za-z_0-9]+ )?[*]?$recv(\\[[^]]*\\])?\\) $name\\("
	else
		re="^func $name(\\[[^(]*\\])?\\("
	fi
	for f in "$dir"/*.go; do
		n=$(grep -cE "$re" "$f" || true)
		[ "$n" -gt 0 ] || continue
		total=$((total + n))
		sed -E "/$re/i\\
//\\
//lean:weak demand" "$f" > "$work/marked.go"
		cat "$work/marked.go" > "$f"
	done
	echo "$total"
}

: > "$work/rows"
: > "$work/functions"
failed=0
while IFS=$'\t' read -r mod version bar pkg fn tags status; do
	key=$(printf '%s-%s' "$mod" "$fn" | tr '/' '_')
	fail() {
		echo "stdlib-demand: $mod $fn: $1" >&2
		failed=1
	}
	dir=$(cd "$work" && go mod download -json "$mod@$version" | jq -r '.Dir // empty') || true
	[ -d "$dir" ] || { fail "no module directory"; continue; }
	copy=$work/$key
	cp -R "$dir" "$copy"
	chmod -R u+w "$copy"
	[ -f "$copy/go.mod" ] || printf 'module %s\n\ngo 1.24\n' "$mod" > "$copy/go.mod"
	# The tests can need modules that go.sum does not have.
	find "$copy" -name '*_test.go' -delete
	marked=$(mark "$copy/$pkg" "$fn")
	# Two: the same function in two files with different build tags.
	[ "$marked" -ge 1 ] || { fail "no such function"; continue; }
	flags="-mod=mod"
	[ "$tags" = - ] || flags="$flags -tags=$tags"
	if ! (cd "$copy" && GOFLAGS="$flags" "$work/go2lean" needs -json "$pkg") > "$raw/$key.json" 2> "$raw/$key.err" ||
		! jq -e . "$raw/$key.json" > /dev/null 2>&1; then
		fail "go2lean needs failed: $(head -1 "$raw/$key.err")"
		continue
	fi
	jq -r --arg id "$mod"$'\t'"$fn"$'\t'"$bar" '
		.models[]? | [$id, .name, .count] | map(tostring) | join("\t")' "$raw/$key.json" >> "$work/rows"
	# What else stops it: different messages, and places. A contract that is missing (a
	# //lean:decreases) is not counted, because the proof can add it.
	other=$(jq -r '
		def messages: map(.name | gsub("\\(line [0-9]+\\)"; "")) | unique | length;
		[.unsupported[]?] as $u | [.otherModules[]?] as $o |
		([.other[]? | select(.message | startswith("internal error"))] | length) as $i |
		[($u + $o | messages) + $i, ([$u[], $o[] | .count] | add // 0) + $i,
		 ([$u[] | select(.name == "a type or a function that the model of another package leaves out")] | length)] | @tsv' "$raw/$key.json")
	printf '%s\t%s\t%s\t%s\t%s\n' "$mod" "$fn" "$bar" "$status" "$other" >> "$work/functions"
	chmod -R u+w "$copy"
	rm -rf "$copy"
done < <(tail -n +2 "$demand/headlines.tsv")
[ "$failed" -eq 0 ] || { echo "stdlib-demand: some rows failed; nothing written" >&2; exit 1; }

{
	printf 'module\tfunction\tbar\tsymbol\tplaces\n'
	sort -u "$work/rows"
} > "$demand/blockers.tsv"

[ -f "$raw/survey/summary.tsv" ] || "$root/scripts/needs-survey.sh" "$raw/survey" >&2
[ ! -s "$raw/survey/failures.tsv" ] || { cat "$raw/survey/failures.tsv" >&2; exit 1; }

sort "$work/functions" > "$work/functions.sorted"
{
	cat <<EOF
# What the headline functions need from the standard library

Made by \`scripts/stdlib-demand.sh\` from [headlines.tsv](headlines.tsv), with go2lean at $(git -C "$root" log -1 --abbrev=12 --format='%h of %cs' -- cmd internal lean go.mod). Don't edit it by hand. It helps to choose the next models of the standard library ([#1646](https://github.com/kitproj/go2lean/issues/1646)).

- A **headline function** is a function that the headline theorems of a popular library are about. For a row with the status \`guess\`, nobody has written the theorems yet, and the function is only the likely main entry point.
- A **gap** is a function or a type of the standard library that the headline function reaches and that has no model.
- **Other blockers** are the different messages of \`needs\` about anything else that stops the function: constructs that the translator refuses, and types of other modules. A message can name a variable, so one construct can give several.

EOF
	awk -F'\t' '
		FILENAME == ARGV[1] { if (FNR > 1) gaps[$1 "\t" $2]++; next }
		{ n++; g = gaps[$1 "\t" $2] + 0
		  if (!g && !$5) free++
		  else if (!g) tr++
		  else if (!$5) lib++
		  else both++ }
		END {
			printf "Of the %d headline functions, %d have no blocker, %d have only blockers outside the standard library, %d have both, and **%d have only gaps of the standard library**: these are the ones that a new model alone would free.\n\n", n, free, tr, both, lib
		}' "$demand/blockers.tsv" "$work/functions.sorted"
	cat <<'EOF'
## The gaps, in order

By the MVP functions that they block, then the GA functions, then the modules of the survey. The closest function is the blocked one with the fewest other things to do: its other gaps, and its other blockers. The survey is [needs-survey.sh](../../scripts/needs-survey.sh): all the code of its 25 modules, and not only the headline functions.

| Gap | MVP functions | GA functions | Closest function (other gaps, other blockers) | Survey: modules | Survey: places |
|---|---:|---:|---|---:|---:|
EOF
	awk -F'\t' '
		FILENAME == ARGV[1] { if ($1 == "library") { sp[$3] = $4; sm[$3] = $5 }; next }
		FILENAME == ARGV[2] { other[$1 "\t" $2] = $5; next }
		FNR == 1 { next }
		{ k = $1 "\t" $2; gaps[k]++; row[++n] = $4 "\t" k; if ($3 == "MVP") mvp[$4]++; else ga[$4]++ }
		END {
			for (i = 1; i <= n; i++) {
				split(row[i], r, "\t"); s = r[1]; k = r[2] "\t" r[3]
				c = gaps[k] - 1 + other[k]
				if (!(s in best) || c < best[s]) { best[s] = c; who[s] = r[2] " `" r[3] "` (" gaps[k] - 1 ", " other[k] ")" }
			}
			for (s in best) printf "%s\t%d\t%d\t%s\t%d\t%d\n", s, mvp[s], ga[s], who[s], sm[s], sp[s]
		}' "$raw/survey/summary.tsv" "$work/functions.sorted" "$demand/blockers.tsv" |
		sort -t $'\t' -k2,2nr -k3,3nr -k5,5nr -k6,6nr -k1,1 |
		awk -F'\t' '{ printf "| `%s` | %d | %d | %s | %d | %d |\n", $1, $2, $3, $4, $5, $6 }'
	cat <<'EOF'

## The headline functions

"Hidden" means that the function uses something that the model of another package of the module leaves out. `needs` does not say why, so there can be more gaps behind it.

| Library | Function | Bar | Status | Gaps | Other blockers (places) | Hidden |
|---|---|---|---|---:|---:|---|
EOF
	awk -F'\t' '
		FILENAME == ARGV[1] { if (FNR > 1) gaps[$1 "\t" $2]++; next }
		{ printf "| %s | `%s` | %s | %s | %d | %d (%d) | %s |\n", $1, $2, $3, $4, gaps[$1 "\t" $2], $5, $6, $7 ? "yes" : "" }' "$demand/blockers.tsv" "$work/functions.sorted"
	cat <<'EOF'

## Limits

- A function with no blocker is not proved. Its proof can still need contracts, or a model that says more: `needs` doesn't tell whether a model is exact enough for a theorem.
- `needs` can stop at an error, so a fix can show a new blocker behind it.
- There are one or two functions for each library, and many are guesses. Read the order as a list of candidates, and not as a measurement.
- Kit is one of the 20 projects of the MVP, and it is not here: it is measured in its own issue ([#928](https://github.com/kitproj/go2lean/issues/928)).
EOF
} > "$work/ranking.md"
mv "$work/ranking.md" "$demand/ranking.md"
echo "stdlib-demand: $(grep -c . "$work/functions.sorted") functions, $(tail -n +2 "$demand/blockers.tsv" | cut -f4 | sort -u | grep -c .) gaps"
