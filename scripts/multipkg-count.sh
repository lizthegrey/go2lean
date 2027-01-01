#!/usr/bin/env bash
# The stand-in for the README row "Multi-package programs": of the uses of a
# declaration of another package of the same module, in the 25 pinned survey
# modules (the list of scripts/needs-survey.sh), the share that go2lean has a
# model for.
#
# Usage: scripts/multipkg-count.sh [OUT_DIR]      (default: multipkg-count.out/)
#
# A use is an identifier that names a type, a function, a method or a
# package-level variable of another package of the module (not a constant, a
# field, or anything of the standard library or of another module). A name in a
# declaration such as var _ I = (*T)(nil) is not a use: only the compiler reads it,
# and the model leaves it out. The verdict of a use:
#   ok        the model of the other package has the declaration, and no rule
#             about package boundaries refuses the line of the use
#   left-out  the model of the other package does not have the declaration
#   refused   it has it, but a rule about package boundaries refuses the line
# A use that is ok can become refused later: the translator can skip a rule in a
# function that has another error.
# Test files are not counted, as go2lean does not read them.
#
# A use that is ok says nothing about the function around it: a function names the type of
# another package, and then does not translate. So there is a second count, of functions:
# the ones with a use of another package in their receiver, parameters, results or body.
#   in the model         the model of the package has the function: it translates, with all
#                        that it uses
#   stopped here         it does not, and a declaration of another package that it uses has
#                        no model. This can be the reason or not
#   stopped elsewhere    it does not, and each one that it uses has a model
# A loop with no //lean:decreases line counts as not translated, as the modules have no
# contracts. Neither count says that somebody can prove something about the code.
#
# Writes OUT_DIR/uses.tsv (module, position, kind, name, verdict, reason) and
# OUT_DIR/modules.tsv (module, uses, ok, left-out, refused, packages that use
# another one, packages with each use ok) and OUT_DIR/funcs.tsv (module, package, function,
# uses, uses with no model, verdict, reason), and prints the summary. Needs go, jq
# and the toolchain go1.24.11. Set JOBS for the number of modules at a time.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
out=${1:-$root/multipkg-count.out}
export GOTOOLCHAIN=go1.24.11 GOWORK=off LC_ALL=C
work=$(mktemp -d)
trap 'chmod -R u+w "$work" 2>/dev/null; rm -rf "$work"' EXIT
mkdir -p "$out"
rm -f "$out"/*.tsv
(cd "$root" && go build -o "$work/multipkg" ./cmd/multipkg)

one() {
	mod=$1 work=$2
	name=${mod%@*}
	file=$(printf '%s' "$name" | tr '/' '_')
	dir=$(go mod download -json "$mod" | jq -r .Dir)
	# pkg/errors has no go.mod, and yaml.v3 needs a checksum for its tests.
	case "$mod" in
	github.com/pkg/errors@* | gopkg.in/yaml.v3@*)
		cp -R "$dir" "$work/$file.src"
		dir=$work/$file.src
		chmod -R u+w "$dir"
		[ -e "$dir/go.mod" ] || printf 'module %s\n\ngo 1.24\n' "$name" > "$dir/go.mod"
		case "$mod" in gopkg.in/yaml.v3@*) (cd "$dir" && go mod download gopkg.in/check.v1) ;; esac
		;;
	esac
	(cd "$dir" && "$work/multipkg" -funcs "$work/$file.fn") | awk -v m="$name" '{ print m "\t" $0 }' > "$work/$file.tsv"
	awk -v m="$name" '{ print m "\t" $0 }' "$work/$file.fn" > "$work/$file.funcs"
}
export -f one
sed -n "/^modules='/,/'\$/p" "$root/scripts/needs-survey.sh" | sed "s/^modules='//; s/'\$//" |
	xargs -P "${JOBS:-2}" -I{} bash -euo pipefail -c 'one "$1" "$2"' _ {} "$work"

sort "$work"/*.tsv > "$out/uses.tsv"
sort "$work"/*.funcs > "$out/funcs.tsv"
awk -F'\t' '
	{ n[$1]++; v[$1, $5]++; p = $2; sub(/:[0-9]+:[0-9]+$/, "", p); if (!sub(/\/[^\/]*$/, "", p)) p = "."
	  if (!(($1, p) in seen)) { seen[$1, p] = 1; pk[$1]++ }
	  if ($5 != "ok") bad[$1, p] = 1 }
	END {
		for (k in seen) { split(k, a, SUBSEP); if (!(k in bad)) full[a[1]]++ }
		for (m in n) printf "%s\t%d\t%d\t%d\t%d\t%d\t%d\n", m, n[m], v[m, "ok"], v[m, "left-out"], v[m, "refused"], pk[m], full[m]
	}' "$out/uses.tsv" | sort > "$out/modules.tsv"

awk -F'\t' 'BEGIN { printf "%-36s %6s %6s %6s %6s  %s\n", "module", "uses", "ok", "left", "refus", "packages ok" }
	{ printf "%-36s %6d %6d %6d %6d  %d of %d\n", $1, $2, $3, $4, $5, $7, $6
	  u += $2; ok += $3; p += $6; f += $7; share += $3 / $2; n++ }
	function pct(x) { return sprintf("%.1f%%", int(1000 * x) / 10) } # rounds down
	END { if (!n) exit 1
	  printf "\nmodules with a use of another package: %d of 25\n", n
	  printf "uses with a model: %d of %d (%s)\n", ok, u, pct(ok / u)
	  printf "mean of the modules: %s\n", pct(share / n)
	  printf "packages with a model for each use: %d of %d\n", f, p }' "$out/modules.tsv"

awk -F'\t' '
	{ n[$1]++; v[$1, $6]++; N++; V[$6]++ }
	function pct(x) { return sprintf("%.1f%%", int(1000 * x) / 10) } # rounds down
	END { if (!N) exit 1
	  printf "\n%-36s %6s %6s %6s %6s\n", "functions that use another package", "funcs", "model", "here", "elsew"
	  for (m in n) printf "%-36s %6d %6d %6d %6d\n", m, n[m], v[m, "in-model"], v[m, "no-lost"], v[m, "no"] | "sort"
	  close("sort")
	  printf "\nfunctions in the model: %d of %d (%s)\n", V["in-model"], N, pct(V["in-model"] / N)
	  printf "stopped here: %d; stopped elsewhere: %d\n", V["no-lost"], V["no"] }' "$out/funcs.tsv"
