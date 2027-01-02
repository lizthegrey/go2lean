package diff

import (
	"path/filepath"
	"testing"
)

// c, ok := err.(I) for an interface that error types of the package implement
// (issue #1630): the proof of each function Bad… fails, and no other.
func TestErrAssertProof(t *testing.T) {
	t.Parallel()
	badProofs(t, "errassertproof", 5)
}

// The assertion and the calls give what Go gives.
func TestErrAssertDiff(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "errassertproof"), Options{LeanDir: needLean(t), Cases: 20, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed) != 0 || r.Calls == 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
}
