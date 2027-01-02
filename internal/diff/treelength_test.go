package diff

import (
	"path/filepath"
	"testing"
)

// Functions that go down both sides of a tree, with length(p) as the measure, give the results
// of Go (issue #1566).
func TestTreeLength(t *testing.T) {
	t.Parallel()
	const cases, funcs = 60, 3
	r, err := Run(filepath.Join("testdata", "treelength"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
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
