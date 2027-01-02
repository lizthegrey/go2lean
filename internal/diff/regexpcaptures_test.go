package diff

import (
	"path/filepath"
	"testing"
)

func TestRegexpCaptures(t *testing.T) {
	t.Parallel()
	const cases = 16
	rep, err := Run(filepath.Join("testdata", "regexpcaptures"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls != 3*cases || len(rep.Skipped) != 0 {
		t.Fatalf("%d calls, skipped %v", rep.Calls, rep.Skipped)
	}
	if len(rep.Unknown) != 0 {
		t.Fatalf("expected exact comparisons, got %v", rep.Unknown)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
}

// TestRegexpNil compares the match with nil: it is nil exactly if there is no
// match, also for a match of the empty text.
func TestRegexpNil(t *testing.T) {
	t.Parallel()
	const cases = 24
	r, err := Run(filepath.Join("testdata", "regexpnil"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 5*cases || len(r.Mismatches)+len(r.Failed)+len(r.Unknown)+len(r.Skipped) != 0 {
		t.Fatalf("expected exact comparisons: %+v", r)
	}
}

// TestRegexpVar compares functions that use package-level patterns.
func TestRegexpVar(t *testing.T) {
	t.Parallel()
	const cases = 40
	r, err := Run(filepath.Join("testdata", "regexpvar"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 5*cases || len(r.Mismatches)+len(r.Failed)+len(r.Unknown)+len(r.Skipped) != 0 {
		t.Fatalf("expected exact comparisons: %+v", r)
	}
}
