package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestHeapAny runs the differential test on heap nodes with an any (#1566).
func TestHeapAny(t *testing.T) {
	t.Parallel()
	rep, err := Run(filepath.Join("testdata", "heapany"), Options{LeanDir: needLean(t), Cases: 200, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	// The functions that the test calls use them.
	if strings.Join(rep.Skipped, " ") != "List.Add List.Get List.Set" || rep.Calls != 5*200 {
		t.Errorf("%d calls, want %d; skipped %v", rep.Calls, 5*200, rep.Skipped)
	}
}
