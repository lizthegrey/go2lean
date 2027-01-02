package diff

import (
	"path/filepath"
	"testing"
)

// Structs that contain themselves through a slice give the results of Go (issue #1566).
func TestSelfSlice(t *testing.T) {
	t.Parallel()
	const cases, funcs = 60, 13
	r, err := Run(filepath.Join("testdata", "selfslice"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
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
