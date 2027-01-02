package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestAppendNew runs the differential test on appends to a new slice in expressions
// (#1566): the copy has memory of its own, and the arguments are read in the order of Go.
func TestAppendNew(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "appendnew"), Options{LeanDir: lean, Cases: 60, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	// CallField and Order call them.
	if want := "Field next"; strings.Join(rep.Skipped, " ") != want {
		t.Errorf("skipped %v, want %s", rep.Skipped, want)
	}
	if rep.Calls < 1000 {
		t.Errorf("only %d calls", rep.Calls)
	}
}
