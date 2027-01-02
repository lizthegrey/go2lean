package diff

import (
	"path/filepath"
	"testing"
)

// A deferred call whose receiver is a nil interface, or a nil pointer that the method needs the
// value of, panics at the defer statement (issue #1840).
func TestDeferRecvDiff(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "deferrecv"), Options{LeanDir: needLean(t), Cases: 4, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed)+len(r.Unknown) != 0 || r.Calls == 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
}
