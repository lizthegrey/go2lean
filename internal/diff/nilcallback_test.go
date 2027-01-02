package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestNilCallback runs the differential test on functions that call another one with nil for a
// callback (issue #1935). The model has a copy of the other one, which Go cannot call by its name.
func TestNilCallback(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	dir := filepath.Join("testdata", "nilcallback")
	rep, err := Run(dir, Options{LeanDir: lean, Cases: 40, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	if got := strings.Join(rep.Skipped, " "); !strings.Contains(got, "withNil") || !strings.Contains(got, "pickNil") || strings.Contains(got, "Size") || strings.Contains(got, "Pick") {
		t.Errorf("skipped %v, want withNil and pickNil, and not Size and Pick", rep.Skipped)
	}
	if rep.Calls < 60 {
		t.Errorf("only %d calls", rep.Calls)
	}
	_, err = Refute(dir, "withNil", []string{"1", "2"}, lean)
	if want := "withNil is with for calls with a nil callback"; err == nil || !strings.Contains(err.Error(), want) {
		t.Errorf("refute withNil: %v, want %q", err, want)
	}
}
