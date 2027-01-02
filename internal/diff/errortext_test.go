package diff

import (
	"path/filepath"
	"slices"
	"testing"
)

func TestErrorText(t *testing.T) {
	t.Parallel()
	const cases = 24
	r, err := Run(filepath.Join("testdata", "errortext"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 10*cases || len(r.Mismatches)+len(r.Failed)+len(r.Unknown)+len(r.Skipped) != 0 {
		t.Fatalf("expected exact messages: %+v", r)
	}
}

func TestErrorMethodSets(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "errormethodsets"), Options{LeanDir: needLean(t), Cases: 1, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	wantSkipped := []string{"Mixed.Unwrap", "Text.Unwrap"}
	if r.Calls != 5 || !slices.Equal(r.Skipped, wantSkipped) || len(r.Mismatches)+len(r.Failed)+len(r.Unknown) != 0 {
		t.Fatalf("expected Go and Lean to agree on value and pointer method sets: %+v", r)
	}
}

// TestErrorfSentinel compares the package-level errors of fmt.Errorf with
// constant arguments: the text that the translator computes, and that each is
// equal only to itself.
func TestErrorfSentinel(t *testing.T) {
	t.Parallel()
	const cases = 40
	r, err := Run(filepath.Join("testdata", "errorfsentinel"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 5*cases || len(r.Mismatches)+len(r.Failed)+len(r.Unknown)+len(r.Skipped) != 0 {
		t.Fatalf("expected Go and Lean to agree on each error: %+v", r)
	}
}
