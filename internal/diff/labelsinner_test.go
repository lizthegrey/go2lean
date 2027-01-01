package diff

import (
	"path/filepath"
	"testing"
)

// TestLabelsInner compares a goto back to a label in an inner block: a case of
// a switch, an if, a block in the loop of another label.
func TestLabelsInner(t *testing.T) {
	t.Parallel()
	const cases = 200
	r, err := Run(filepath.Join("testdata", "labelsinner"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 5*cases || len(r.Mismatches)+len(r.Failed)+len(r.Unknown)+len(r.Skipped) != 0 {
		t.Fatalf("expected exact comparisons: %+v", r)
	}
}
