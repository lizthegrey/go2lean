package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestShift runs the differential test on moves of the elements of a slice whose elements
// hold memory (#1566), with writes through the elements after that.
func TestShift(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "shift"), Options{LeanDir: lean, Cases: 80, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	// The functions that the test calls use them.
	if want := "build T.sum T.del T.put items.insertAt' items.removeAt'"; strings.Join(rep.Skipped, " ") != want {
		t.Errorf("skipped %v, want %s", rep.Skipped, want)
	}
	if rep.Calls != 8*80 {
		t.Errorf("%d calls, want %d", rep.Calls, 8*80)
	}
}
