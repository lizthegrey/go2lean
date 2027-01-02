package diff

import (
	"path/filepath"
	"testing"
)

// A value in an any has the type that it has in Go, also when two types are the same
// type in Lean, and an assertion gives the value back (issue #1618).
func TestAnyForms(t *testing.T) {
	t.Parallel()
	const cases = 60
	r, err := Run(filepath.Join("testdata", "anyforms"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if want := 8 * cases; r.Calls < want {
		t.Errorf("%d calls, want at least %d: a function of the test is not translated", r.Calls, want)
	}
}

// TestAnyShow compares the dynamic type and the fields of an any with Go, also where
// the type has a String method (issue #1649).
func TestAnyShow(t *testing.T) {
	t.Parallel()
	const cases = 20
	r, err := Run(filepath.Join("testdata", "anyshow"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if want := 6 * cases; r.Calls < want {
		t.Errorf("%d calls, want at least %d", r.Calls, want)
	}
}

// TestAnyFields runs functions with an any in a struct, a named type and a map.
func TestAnyFields(t *testing.T) {
	t.Parallel()
	const cases = 40
	r, err := Run(filepath.Join("testdata", "anyfields"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if want := 14 * cases; r.Calls < want {
		t.Errorf("%d calls, want at least %d", r.Calls, want)
	}
}
