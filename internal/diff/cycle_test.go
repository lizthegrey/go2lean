package diff

import (
	"path/filepath"
	"testing"
)

// Stores of a node beside another name of it that make no cycle give the results of Go (issue
// #1877).
func TestCycleOK(t *testing.T) {
	t.Parallel()
	const cases, funcs = 60, 22
	r, err := Run(filepath.Join("testdata", "cycleok"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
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
