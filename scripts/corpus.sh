#!/usr/bin/env bash
# Run the corpus of popular Go modules (corpus/, item 4 of issue #255).
#
# For each module dir corpus/<name>/ (or the dirs given as arguments):
#   1. fetch module.txt (path@version) with go mod download, and copy it to a
#      scratch module. If the entry has a goflags.txt, all the steps run with
#      it in GOFLAGS: one -tags flag, for a proof of one build of the module.
#      If it has a package.txt, the entry is about that package: one directory
#      in the module, such as simplelru. Else it is the one at the root;
#   2. check that contracts.patch adds or removes only Go comment lines (the
#      code of the library does not change), and apply it;
#   3. make the Lake project with go2lean init, with the Go2Lean library of
#      this checkout (lean/), and put proofs.lean in place as <pkg>_proofs.lean;
#   4. run go2lean check (gen, the build, the axiom check), run-diff and
#      needs -all, and refute on each line of probes.txt, which must give the
#      same result in Go and in Lean;
#   5. print a summary, with the share of the functions that gen translates.
#
# With --gen first, only steps 1 to 3 and go2lean gen: no Lean, and seconds for
# all modules (make corpus-gen). It fails if gen fails, if gen adds a proof to
# proofs.lean, or if a function with a proof there no longer translates. It
# proves nothing: a change of a model can break a proof with no change here.
# With --gen --update, it writes the proofs that gen adds into proofs.lean. They
# are a guess until Lean checks them, so run the entry without --gen after it.
#
# Build the library first (cd lean && lake build); make corpus does. The exit
# status is 1 if a module fails. Set CORPUS_WORK to keep the scratch modules
# in that directory.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)

# One version of Go, so that an entry gives the same result everywhere: what
# translates can depend on it (the model of json.Marshal is only for some
# builds). The other scripts that run go2lean on modules have the same one.
export GOTOOLCHAIN=go1.24.11

# comment_only fails if a line that the patch adds or removes is not a Go
# comment, or if the patch changes a file that is not a .go file.
comment_only() {
	awk '
		/^diff --git / { if ($3 !~ /\.go$/) { print "not a Go file: " $3; bad = 1 } ; next }
		/^(\+\+\+|---) / { next }
		/^[+-]/ { if (substr($0, 2) !~ /^[ \t]*\/\//) { print "not a comment: " $0; bad = 1 } }
		END { exit bad }
	' "$1"
}

# translated_in counts the functions of a Go file that the model has. Each one has its
# file and line in the model. The model can also have functions that are not in the file:
# copies of functions of another package, whose file can have the same name, and functions
# that go2lean makes of a function literal or for a nil callback. So the type of the
# receiver and the name must be those of the func line of the file (issue #1987). A method
# with its receiver over more than one line, or with parentheses in it, does not count.
# LC_ALL=C is for gawk, which refuses a range of bytes in UTF-8.
translated_in() {
	LC_ALL=C awk -v file="$(basename "$1")" '
		# key gives "Type.Name" for the text after "func ".
		function key(s, recv) {
			recv = ""
			if (s ~ /^\(/) {
				recv = substr(s, 2, index(s, ")") - 2)
				s = substr(s, index(s, ")") + 2)
				sub(/\[.*/, "", recv)
				sub(/.*[ *]/, "", recv)
			}
			sub(/[^_[:alnum:]\200-\377].*/, "", s)
			return recv "." s
		}
		FNR == NR { if (/^func /) at[FNR] = key(substr($0, 6)); next }
		/^\/-- `func / {
			place = $0
			if (!match(place, /` \([^()]*:[0-9]+\)/)) next
			place = substr(place, RSTART + 3, RLENGTH - 4)
			line = place
			sub(/.*:/, "", line)
			name = key(substr($0, 11))
			if (place != file ":" line || !(line in at)) next
			# The model does not say the receiver of a //lean:trusted method.
			if (at[line] == name || name ~ /^\./ && substr(at[line], index(at[line], ".")) == name) {
				n++
				delete at[line] # the model has a generic function once for each type
			}
		}
		END { print n + 0 }
	' "$1" "$2"
}

# One module, in its own process, so that set -e stops it at the first error.
if [ "${1:-}" = "--one" ]; then
	dir=${2%/}
	work=$3
	go2lean="$work/go2lean"
	name=$(basename "$dir")
	mod=$(tr -d '[:space:]' < "$dir/module.txt")
	echo "== $name: $mod"
	tags=""
	if [ -f "$dir/goflags.txt" ]; then
		tags=$(tr -d '[:space:]' < "$dir/goflags.txt")
		[[ "$tags" =~ ^-tags=[A-Za-z0-9_.,]+$ ]] || { echo "goflags.txt: want one -tags flag, got $tags"; false; }
		export GOFLAGS="${GOFLAGS:+$GOFLAGS }$tags"
		echo "   build: $tags (the proofs are for this build only)"
	fi
	sub=.
	package=""
	if [ -f "$dir/package.txt" ]; then
		sub=$(tr -d '[:space:]' < "$dir/package.txt")
		[[ "$sub" =~ ^[A-Za-z0-9_-]+(/[A-Za-z0-9_-]+)*$ ]] || { echo "package.txt: want a directory in the module, got $sub"; false; }
		echo "   package: $sub"
		package=$sub
		sub="./$sub"
	fi
	src=$(go mod download -json "$mod" | sed -n 's/^[[:space:]]*"Dir": "\(.*\)",$/\1/p')
	[ -n "$src" ] || { echo "go mod download $mod: no Dir"; false; }
	scratch="$work/$name"
	rm -rf "$scratch"
	mkdir -p "$scratch"
	cp -R "$src/." "$scratch/"
	chmod -R u+w "$scratch"
	if [ ! -f "$scratch/go.mod" ]; then
		# A module from before Go modules. Go gives a dependency with no go line
		# the language of Go 1.16.
		printf 'module %s\n\ngo 1.16\n' "${mod%@*}" > "$scratch/go.mod"
	fi

	comment_only "$dir/contracts.patch"
	(cd "$scratch" && git apply "$dir/contracts.patch")

	cd "$scratch"
	"$go2lean" init > /dev/null
	# The library of this checkout, not the one on GitHub.
	awk -v lib="$root/lean" '
		/^git = "https:\/\/github.com\/kitproj\/go2lean"$/ { print "path = \"" lib "\""; next }
		/^rev = / || /^subDir = / { next }
		{ print }
	' lakefile.toml > lakefile.toml.new
	mv lakefile.toml.new lakefile.toml
	# The path of the files that go2lean makes for the package: <pkg>, with its directory.
	pkg=$(go list -f '{{.Name}}' "$sub")
	[ "$sub" = . ] || pkg="${sub#./}/$pkg"
	if [ -f "$dir/proofs.lean" ]; then
		cp "$dir/proofs.lean" "${pkg}_proofs.lean"
	fi

	if [ -n "${CORPUS_GEN_ONLY:-}" ]; then
		"$go2lean" gen "$sub" > gen.log 2>&1 || { tail -40 gen.log; false; }
		if ! cmp -s "$dir/proofs.lean" "${pkg}_proofs.lean"; then
			echo "   gen added proofs, so these functions translate now and $dir/proofs.lean has no proof of them:"
			{ diff "$dir/proofs.lean" "${pkg}_proofs.lean" || true; } | sed -n 's/^> theorem \([^ ]*\)\.correct .*/     \1/p'
			if [ -n "${CORPUS_GEN_UPDATE:-}" ]; then
				cp "${pkg}_proofs.lean" "$dir/proofs.lean"
				echo "   added the proofs that gen wrote. Lean has not checked them: run ./scripts/corpus.sh corpus/$name"
			else
				echo "   to add the proofs that gen wrote: ./scripts/corpus.sh --gen --update corpus/$name"
				echo "   then check them with Lean:        ./scripts/corpus.sh corpus/$name"
				false
			fi
		fi
		# gen leaves out a function with no contract that it cannot translate,
		# with status 0, and the old proof of it stays in proofs.lean.
		sed -n 's/^theorem \([^ ]*\)\.correct .*/\1/p' "$dir/proofs.lean" | sort > proved.txt
		sed -n 's/^abbrev \([^ ]*\)\.spec .*/\1/p' "${pkg}_gen.lean" | sort > specs.txt
		lost=$(comm -23 proved.txt specs.txt)
		if [ -n "$lost" ]; then
			echo "   these functions have a proof in $dir/proofs.lean, and do not translate now:"
			echo "$lost" | sed 's/^/     /'
			false
		fi
		echo "$name ($mod${tags:+, $tags}${package:+, package $package}): ok — it translates (no proof was checked)" > "$work/$name.summary"
		exit
	fi

	"$go2lean" check "$sub" > check.log 2>&1 || { tail -40 check.log; false; }
	theorems=$(grep '^checked .* theorems' check.log)
	contracts=$(grep '^checked .* contracts' check.log)
	trusted=$(grep '^the proofs trust these contracts' check.log | sed 's/.*: //' || true)
	echo "   $theorems"
	echo "   $contracts"
	echo "   trusted: ${trusted:-none}"

	"$go2lean" run-diff "$sub" > diff.log 2>&1 || { tail -40 diff.log; false; }
	diffs=$(head -1 diff.log | sed 's/^[^:]*: //')
	echo "   run-diff: $diffs"

	probes=0
	probed=0
	if [ -f "$dir/probes.txt" ]; then
		while IFS= read -r line; do
			case "$line" in '' | '#'*) continue ;; esac
			probes=$((probes + 1))
			fn=${line%% *}
			arg=${line#* }
			"$go2lean" refute "$fn" "$arg" > probe.log 2>&1 || true
			leanOut=$(grep -m1 '^  Lean: ' probe.log | sed 's/^  Lean: //' || true)
			goOut=$(grep -m1 '^  Go:   ' probe.log | sed 's/^  Go:   //' || true)
			if [ -z "$leanOut" ] || [ -z "$goOut" ]; then
				echo "   probe $line: no result"
				cat probe.log
				false
			fi
			case "$leanOut" in
			*"(model only:"*)
				# The model reaches a placeholder (docs/trust.md): Lean
				# does not know that value, so there is nothing to compare.
				continue ;;
			esac
			if [ "$leanOut" != "$goOut" ]; then
				echo "   probe $line: Go and Lean differ"
				cat probe.log
				false
			fi
			probed=$((probed + 1))
		done < "$dir/probes.txt"
		echo "   probes: $probed of $probes the same in Go and Lean, $((probes - probed)) not compared (a placeholder)"
	fi

	"$go2lean" needs -all "$sub" > needs.log 2>&1 || true
	models=$(grep '^Library code with no model:' needs.log | sed 's/^Library code with no model: //' || true)
	constructs=$(grep '^Unsupported constructs:' needs.log | sed 's/^Unsupported constructs: //' || true)
	echo "   needs -all: library code with no model ${models:-0}; unsupported constructs ${constructs:-0}"

	# The translate share (item 3 of issue #255): the functions and methods
	# that gen translates, of all those in the Go files of the package.
	translated=0
	total=0
	for f in $(go list -f '{{join .GoFiles " "}}' "$sub"); do
		total=$((total + $(grep -c '^func ' "$sub/$f" || true)))
		translated=$((translated + $(translated_in "$sub/$f" "${pkg}_gen.lean")))
	done
	echo "   translated: $translated of $total functions"

	case "$diffs" in *", 0 with different results"*) result="ok" ;; *) result="FAIL (run-diff)" ;; esac
	notes="$theorems; trusted: ${trusted:-none}; run-diff: $diffs; probes: $probed of $probes the same; needs -all: no model ${models:-0}, unsupported ${constructs:-0}; translated: $translated of $total functions"
	echo "$name ($mod${tags:+, $tags}${package:+, package $package}): $result — $notes" > "$work/$name.summary"
	[ "$result" = ok ]
	exit
fi

if [ "${1:-}" = "--gen" ]; then
	shift
	export CORPUS_GEN_ONLY=1
	if [ "${1:-}" = "--update" ]; then
		shift
		export CORPUS_GEN_UPDATE=1
	fi
fi

work=${CORPUS_WORK:-}
if [ -z "$work" ]; then
	work=$(mktemp -d)
	trap 'rm -rf "$work"' EXIT
fi
mkdir -p "$work"

go2lean="$work/go2lean"
(cd "$root" && go build -o "$go2lean" ./cmd/go2lean)

if [ $# -eq 0 ]; then
	# Only the modules: corpus/golean and corpus/goose hold the pass lists of
	# the other runners, and have no module.txt.
	set --
	for d in "$root"/corpus/*/; do
		if [ -f "$d/module.txt" ]; then set -- "$@" "$d"; fi
	done
fi

status=0
for dir in "$@"; do
	name=$(basename "${dir%/}")
	rm -f "$work/$name.summary"
	if ! "$BASH" "$0" --one "$(cd "$dir" && pwd)" "$work"; then
		status=1
		[ -f "$work/$name.summary" ] || echo "$name: FAIL" > "$work/$name.summary"
	fi
done

echo
echo "== corpus summary"
for dir in "$@"; do
	cat "$work/$(basename "${dir%/}").summary"
done
exit $status
