package diff

import (
	"path/filepath"
	"testing"
)

// A struct with a field that has no model, and that implements an interface only with a pointer,
// gives the results of Go (issue #1566).
func TestOmittedPointer(t *testing.T) {
	t.Parallel()
	const cases, funcs = 60, 5
	r, err := Run(filepath.Join("testdata", "omittedpointer"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if r.Calls != funcs*cases {
		t.Errorf("%d calls of %d functions, want %d; skipped %v", r.Calls, r.Calls/cases, funcs, r.Skipped)
	}
}

// The functions of a struct with an interface of the package in a field, which the model leaves
// out, have their default proofs, and a false contract has none (issue #1566).
func TestOmittedInterfaceProofs(t *testing.T) {
	t.Parallel()
	badProofs(t, "omittediface", 1)
}
