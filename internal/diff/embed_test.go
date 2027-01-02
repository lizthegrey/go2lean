package diff

import (
	"path/filepath"
	"testing"
)

// A struct gets the methods of an embedded error or pointer, and they panic if
// that is nil (issue #1630): the proof of each function Bad… fails, and no other.
func TestEmbedProof(t *testing.T) {
	t.Parallel()
	badProofs(t, "embedproof", 7)
}

// The promoted methods give what Go gives.
func TestEmbedDiff(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "embedproof"), Options{LeanDir: needLean(t), Cases: 20, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed) != 0 || r.Calls == 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
}
