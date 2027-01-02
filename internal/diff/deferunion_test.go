package diff

import (
	"path/filepath"
	"slices"
	"testing"
)

// TestDeferUnion checks that a deferred call of a generic function with a union constraint
// runs the definition for its types, and panics where Go does (issue #1577), and that a
// generic function that the test cannot call is skipped (issue #1714).
func TestDeferUnion(t *testing.T) {
	t.Parallel()
	const cases = 40
	r, err := Run(filepath.Join("testdata", "deferunion"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if want := 12 * cases; r.Calls != want {
		t.Errorf("%d calls, want %d: a function of the test is not translated", r.Calls, want)
	}
	for _, name := range []string{"skip_string", "zero"} {
		if !slices.Contains(r.Skipped, name) {
			t.Errorf("%s is not in the skipped functions %v", name, r.Skipped)
		}
	}
}
