package diff

import (
	"path/filepath"
	"testing"
)

// A node of the heap with a time.Time in it (issue #1850): a write through one name is seen
// through the other one, and a new node has the zero time.
func TestHeapTime(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "heaptime"), Options{LeanDir: needLean(t), Cases: 20, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed) != 0 || r.Calls != 40 {
		t.Fatalf("unexpected results: %+v", r)
	}
}
