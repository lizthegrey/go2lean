package diff

import (
	"path/filepath"
	"testing"
)

// TestSmallValues compares string(x) of small integers, functions of unicode
// as values, and %s of a []byte.
func TestSmallValues(t *testing.T) {
	t.Parallel()
	const cases = 60
	r, err := Run(filepath.Join("testdata", "smallvalues"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 12*cases || len(r.Mismatches)+len(r.Failed)+len(r.Unknown)+len(r.Skipped) != 0 {
		t.Fatalf("expected exact comparisons: %+v", r)
	}
}
