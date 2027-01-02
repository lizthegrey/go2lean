package diff

import (
	"path/filepath"
	"slices"
	"testing"
)

// TestAnyMap checks that a map with an any key gives the results of Go, and that a call with
// a key that is not plain has a result that the model does not know (issue #340).
func TestAnyMap(t *testing.T) {
	t.Parallel()
	const cases = 40
	r, err := Run(filepath.Join("testdata", "anymap"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if want := 10 * cases; r.Calls != want {
		t.Errorf("%d calls, want %d: a function of the test is not translated", r.Calls, want)
	}
	if len(r.Unknown) == 0 || len(r.Unknown) >= cases {
		t.Errorf("%d calls with an unknown result, want some of the %d of WithErr", len(r.Unknown), cases)
	}
	for _, u := range r.Unknown {
		if u.Go != "1" || !slices.Contains(u.Placeholders, otherKey) {
			t.Errorf("unexpected unknown result: %+v", u)
		}
	}
}
