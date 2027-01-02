package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestHeapSearch runs the differential test on the function literals of sort.Search
// that read the heap (issue #90).
func TestHeapSearch(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "heapsearch"), Options{LeanDir: lean, Cases: 40, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	// Two and Radix call the others, whose nodes run-diff does not make. Lifted_f is the
	// function that Lifted calls.
	if want := "find update Lifted_f node.addEdge node.getEdge node.updateEdge Get Insert"; strings.Join(rep.Skipped, " ") != want {
		t.Errorf("skipped %v, want %s", rep.Skipped, want)
	}
	if rep.Calls < 300 {
		t.Errorf("only %d calls", rep.Calls)
	}
}
