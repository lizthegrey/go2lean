package diff

import (
	"path/filepath"
	"slices"
	"testing"
)

// A node of the heap in another one (issue #1850): the root of each list is one node, which the
// code has by its address and by its fields.
func TestHeapInner(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "heapinner"), Options{LeanDir: needLean(t), Cases: 60, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed)+len(r.Unknown) != 0 || r.Calls != 180 {
		t.Errorf("unexpected results: %+v", r)
	}
	if !slices.Contains(r.Skipped, "Takes") || slices.Contains(r.Skipped, "Ops") || slices.Contains(r.Skipped, "Span") {
		t.Errorf("the test ran the wrong functions: it skipped %v", r.Skipped)
	}
}
