# Run the same checks as CI.
.PHONY: all test go lean corpus corpus-gen golean-corpus goose-semantics kit-search

# The modules of the library to check: the library, and the proofs of the
# copies of standard library packages in std/.
LIB = Go2Lean Go2Lean.Proofs.Bits Go2Lean.Proofs.Unicode Go2Lean.Proofs.Utf8 Go2Lean.Proofs.Url
# The spikes (#89, #1910): Lean written by hand, so not named _gen and _proofs,
# and the default check of CheckAxioms does not find it.
SPIKE = spike/heap/heap_verify.lean spike/heap/heap_diff.lean spike/reflect/reflect_model.lean
# The Go packages whose tests run Lean on the builds of lean/ and of the root
# Lake package. The target go leaves them out, and the target lean runs them
# after those builds, as the lean-test jobs of CI do. (In the go job of CI there is
# no lake, so their tests skip.)
LEAN_GO_PKGS = internal/diff internal/explore cmd/go2lean spike/heap spike/reflect internal/translate/leanmatrix

all: test

test: go lean

go:
	@test -z "$$(gofmt -l .)" || (echo "Run gofmt on:"; gofmt -l .; exit 1)
	go vet ./...
	go test -timeout 30m $$(go list ./... | grep -vxF $(foreach p,$(LEAN_GO_PKGS),-e github.com/kitproj/go2lean/$(p)))

# The library in lean/, then the examples: the Lake project of this Go module
# is at the root, and the Lean files of each example are next to its Go code.
# The library must build with no warning: Lake prints each one again in each check
# of a user (issue #1593).
lean:
	cd lean && lake build --wfail && lake env lean --run scripts/CheckAxioms.lean $(LIB)
	lake build && lake env lean --run lean/scripts/CheckAxioms.lean
	lake env lean --run lean/scripts/CheckAxioms.lean $(SPIKE)
	go test -timeout 30m $(foreach p,$(LEAN_GO_PKGS),./$(p)/)

# The corpus of popular Go modules (corpus/, issue #255 item 4): fetch each one
# at its pinned version, add the contracts of its patch (comments only), and
# run check, run-diff, needs -all and the probes. Not a part of test.
corpus:
	cd lean && lake build
	./scripts/corpus.sh

# Only the translation of each module of the corpus: seconds, with no Lean
# (issue #1651). Run it for a change of what translates, before make corpus.
corpus-gen:
	./scripts/corpus.sh --gen

# The programs of OathTech/golean at a pinned commit (issue #301): run-diff on
# each one, and a count of agree, differ and not translated. Slow (tens of
# minutes); not a part of test. Set GOLEAN_JOBS for more parallel jobs, and
# pass --update to scripts/golean-corpus.sh to rewrite corpus/golean/pass.txt.
golean-corpus:
	cd lean && lake build
	./scripts/golean-corpus.sh

# The semantics tests of goose-lang/goose at a pinned commit (issue #302):
# run-diff on each file, and a count of agree, differ and not translated. A
# minute or two; not a part of test. Pass --update to
# scripts/goose-semantics.sh to rewrite corpus/goose/pass.txt.
goose-semantics:
	cd lean && lake build
	./scripts/goose-semantics.sh

# The complete search of StartServer of Kit at a pinned commit, for the driver in
# corpus/kit: all its states, and not a Lean theorem. It fails if a result or a
# number of states changes. About six minutes with three searches at the same time;
# not a part of test. Set KIT_JOBS for another number: each needs about 2 GB.
# GOTOOLCHAIN is the version in the go.mod of Kit: go2lean cannot read a module for
# a newer Go than the one it was built with, and the go.mod here has an older one.
KIT_JOBS ?= 3
kit-search:
	cd lean && lake build
	GOTOOLCHAIN=go1.26.0 go run ./scripts/kit-search.go -jobs $(KIT_JOBS)
