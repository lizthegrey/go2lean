package diff

import (
	"path/filepath"
	"testing"
)

// TestAliasPartWrite runs the differential test on writes through a part of a slice next
// to names of its elements (#1687). The golden aliaspartwritereject has the programs where
// the name lives after the write.
func TestAliasPartWrite(t *testing.T) {
	t.Parallel()
	rep, err := Run(filepath.Join("..", "translate", "testdata", "aliaspartwrite"), Options{LeanDir: needLean(t), Cases: 40, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	if rep.Calls != 6*40 {
		t.Errorf("%d calls, want %d; skipped %v", rep.Calls, 6*40, rep.Skipped)
	}
}
