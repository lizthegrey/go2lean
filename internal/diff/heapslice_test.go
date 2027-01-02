package diff

import (
	"path/filepath"
	"slices"
	"testing"
)

// TestHeapSlice compares the uses of a part of a slice of a node with Go (issue #1566). A call is
// unknown only where it slices past the length: the model has no capacity.
func TestHeapSlice(t *testing.T) {
	t.Parallel()
	rep, err := Run(filepath.Join("testdata", "heapslice"), Options{LeanDir: needLean(t), Cases: 100, Seed: 4})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	if len(rep.Failed)+len(rep.Skipped) != 0 || rep.Calls != 900 {
		t.Errorf("%d calls, failed %v, skipped %v", rep.Calls, rep.Failed, rep.Skipped)
	}
	for _, u := range rep.Unknown {
		if !slices.Equal(u.Placeholders, []string{sliceCapacity}) || len(u.Call) > 4 && u.Call[:4] == "Run(" {
			t.Errorf("unexpected unknown: %+v", u)
		}
	}
	if len(rep.Unknown) > 100 {
		t.Errorf("%d unknown calls", len(rep.Unknown))
	}
}
