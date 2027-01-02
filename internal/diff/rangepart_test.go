package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestRangePart runs the differential test on ranges over a part of a slice in functions
// that write a slice (#1566).
func TestRangePart(t *testing.T) {
	t.Parallel()
	rep, err := Run(filepath.Join("..", "translate", "testdata", "rangepart"), Options{LeanDir: needLean(t), Cases: 60, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	// Fill and Sum take a *T, which the test does not make.
	if strings.Join(rep.Skipped, " ") != "Fill Sum" || rep.Calls != 3*60 {
		t.Errorf("%d calls, want %d; skipped %v", rep.Calls, 3*60, rep.Skipped)
	}
}
