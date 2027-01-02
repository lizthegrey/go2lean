package diff

import (
	"path/filepath"
	"testing"
)

// A result with the address of a place of a parameter in a new value (&Part{conf: &b.conf}), and
// its callers, give the results of Go (issue #1566).
func TestAddrResult(t *testing.T) {
	t.Parallel()
	const cases, funcs = 60, 10
	r, err := Run(filepath.Join("testdata", "addrresult"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if r.Calls != funcs*cases {
		t.Errorf("%d calls of %d functions, want %d; skipped %v", r.Calls, r.Calls/cases, funcs, r.Skipped)
	}
}
