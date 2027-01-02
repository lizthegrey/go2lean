package diff

import (
	"path/filepath"
	"testing"
)

// An error type with a field that points to a slice (issue #1630): the proof of
// each function Bad… fails, and no other.
func TestErrStackProof(t *testing.T) {
	t.Parallel()
	badProofs(t, "errstackproof", 3)
}

// The functions give what Go gives.
func TestErrStackDiff(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "errstackproof"), Options{LeanDir: needLean(t), Cases: 20, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed) != 0 || r.Calls == 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
}
