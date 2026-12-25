package diff

import (
	"path/filepath"
	"testing"
)

// A type switch on a type parameter runs the case of its type, and its writes
// are writes to the pointer outside it, as in Go. The generic functions are in
// Skipped: the test cannot make a value of a type parameter.
func TestUnionSwitch(t *testing.T) {
	t.Parallel()
	const cases = 40
	r, err := Run(filepath.Join("testdata", "unionswitch"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if want := 3 * cases; r.Calls < want {
		t.Errorf("%d calls, want at least %d: a function of the test is not translated", r.Calls, want)
	}
}
