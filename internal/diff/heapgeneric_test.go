package diff

import (
	"path/filepath"
	"testing"
)

// TestHeapGeneric compares lists and trees of a generic //lean:heap type with Go (#1566).
func TestHeapGeneric(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "heapgeneric"), Options{LeanDir: needLean(t), Cases: 100, Seed: 5})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	t.Logf("%d calls, failed %d, unknown %d, skipped %v", rep.Calls, len(rep.Failed), len(rep.Unknown), rep.Skipped)
}
