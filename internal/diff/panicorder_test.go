package diff

import (
	"path/filepath"
	"testing"
)

// The expressions that checkPanicOrder accepts have the order of Go in the model: the exit of
// a call, or the panic of another operand (issue #1855).
func TestPanicOrderDiff(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "panicorder"), Options{LeanDir: needLean(t), Cases: 8, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed)+len(r.Unknown) != 0 || r.Calls == 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
}
