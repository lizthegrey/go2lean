package diff

import (
	"path/filepath"
	"testing"
)

// TestHeapRange compares range loops over a slice of a node, whose body writes nodes in the ways
// that go2lean accepts, with Go (issue #1754).
func TestHeapRange(t *testing.T) {
	t.Parallel()
	rep, err := Run(filepath.Join("testdata", "heaprange"), Options{LeanDir: needLean(t), Cases: 100, Seed: 3})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	if len(rep.Failed)+len(rep.Unknown)+len(rep.Skipped) != 0 || rep.Calls != 900 {
		t.Errorf("%d calls, failed %v, unknown %v, skipped %v", rep.Calls, rep.Failed, rep.Unknown, rep.Skipped)
	}
}
