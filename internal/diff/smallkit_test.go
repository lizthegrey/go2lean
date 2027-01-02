package diff

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// s == nil on a slice, struct{} and defer in a nested block and in a loop give the results
// of Go (issue #928). randomsmall has programs that a generator made, which mix
// them.
func TestNilStructDefer(t *testing.T) {
	t.Parallel()
	const cases = 60
	for _, tt := range []struct {
		name  string
		funcs int // that the test calls
	}{{"slicenil", 38}, {"targetorder", 47}, {"targetorderheap", 12}, {"targetread", 31}, {"emptystruct", 11}, {"defernested", 13}, {"deferloop", 12}, {"heaporder", 26}, {"heapinout", 10}, {"inoutheap", 4}, {"copypart", 3}, {"heapname", 12}, {"inoutexpr", 7}, {"randomsmall", 42}, {"deferheap", 7}, {"condcalls", 40}, {"condcallsheap", 26}, {"heaptuple", 14}, {"callorder", 14}} {
		t.Run(tt.name, func(t *testing.T) {
			r, err := Run(filepath.Join("testdata", tt.name), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
			if err != nil {
				t.Fatal(err)
			}
			if len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
				t.Fatalf("unexpected results: %+v", r)
			}
			if r.Calls != tt.funcs*cases {
				t.Errorf("%d calls of %d functions, want %d; skipped %v", r.Calls, r.Calls/cases, tt.funcs, r.Skipped)
			}
		})
	}
}

// TestSliceNilInput runs the comparisons of a slice with nil that are an input
// (issue #948): the result for an empty slice is unknown, and no result differs.
func TestSliceNilInput(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("..", "translate", "testdata", "slicenilinput"), Options{LeanDir: needLean(t), Cases: 40, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	unknown := map[string]bool{}
	for _, u := range r.Unknown {
		if !slices.Contains(u.Placeholders, "emptyIsNil") {
			t.Errorf("%s is unknown because of %v, want emptyIsNil", u.Call, u.Placeholders)
		}
		unknown[u.Call] = true
	}
	for _, call := range []string{"C10([])", "Sw([], false)"} {
		if !unknown[call] {
			t.Errorf("%s is not unknown", call)
		}
	}
	for call := range unknown {
		if strings.HasPrefix(call, "C10([") && call != "C10([])" {
			t.Errorf("%s is unknown, and a slice with an element is not nil", call)
		}
	}
}

// TestWriterNil runs the comparison of an io.Writer with nil. run-diff has no
// value for a parameter of type io.Writer, so it calls only the functions with
// a writer of the package, which is not nil. (That writer is os.Stderr: the
// results of the harness go to os.Stdout.)
func TestWriterNil(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("..", "translate", "testdata", "writernil"), Options{LeanDir: needLean(t), Cases: 40, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if r.Calls == 0 || slices.Contains(r.Skipped, "Package") {
		t.Errorf("Package did not run: %+v", r)
	}
}
