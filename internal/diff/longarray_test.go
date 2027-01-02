package diff

import (
	"path/filepath"
	"testing"
)

// A literal with a long run of elements that have no value (issue #338): the proof of each
// function Bad… fails, and no other.
func TestLongArrayProof(t *testing.T) {
	t.Parallel()
	badProofs(t, "longarray", 3)
}

// The elements are those of Go. Before, Lean could not read the model.
func TestLongArrayDiff(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "longarray"), Options{LeanDir: needLean(t), Cases: 20, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed) != 0 || r.Calls == 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
}
