package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestLastAddress runs the differential test on addresses of variables that nothing uses
// again (#1566), with writes through the pointers after that.
func TestLastAddress(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "lastaddress"), Options{LeanDir: lean, Cases: 80, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	// The functions that the test calls use them.
	if want := "Opts.set' makeVersion newStamp Stamp.fill"; strings.Join(rep.Skipped, " ") != want {
		t.Errorf("skipped %v, want %s", rep.Skipped, want)
	}
	if rep.Calls != 8*80 {
		t.Errorf("%d calls, want %d", rep.Calls, 8*80)
	}
}
