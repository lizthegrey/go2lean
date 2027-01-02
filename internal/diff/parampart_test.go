package diff

import (
	"path/filepath"
	"testing"
)

// TestParamPart compares functions that return a part of a slice parameter
// through a variable, and their callers.
func TestParamPart(t *testing.T) {
	t.Parallel()
	const cases = 40
	r, err := Run(filepath.Join("testdata", "parampart"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed)+len(r.Unknown)+len(r.Skipped) != 0 {
		t.Fatalf("expected exact comparisons: %+v", r)
	}
	if r.Calls < 8*cases {
		t.Fatalf("got %d calls, want at least %d", r.Calls, 8*cases)
	}
}
