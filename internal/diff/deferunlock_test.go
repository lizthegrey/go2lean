package diff

import (
	"path/filepath"
	"testing"
)

// A deferred Unlock of a nil *sync.Mutex panics when the call runs, and not at the defer
// statement (issue #1862).
func TestDeferUnlockDiff(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "deferunlock"), Options{LeanDir: needLean(t), Cases: 6, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed)+len(r.Unknown) != 0 || r.Calls == 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
}
