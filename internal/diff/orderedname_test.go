package diff

import (
	"path/filepath"
	"testing"
)

// TestOrderedName compares generic functions whose constraint has the types of cmp.Ordered
// under another name with Go (issue #1566).
func TestOrderedName(t *testing.T) {
	t.Parallel()
	rep, err := Run(filepath.Join("testdata", "orderedname"), Options{LeanDir: needLean(t), Cases: 150, Seed: 6})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	t.Logf("%d calls, failed %v, unknown %d, skipped %v", rep.Calls, rep.Failed, len(rep.Unknown), rep.Skipped)
	if len(rep.Failed)+len(rep.Unknown) != 0 || rep.Calls < 300 {
		t.Errorf("%d calls, failed %v, unknown %v, skipped %v", rep.Calls, rep.Failed, rep.Unknown, rep.Skipped)
	}
}
