package diff

import (
	"strings"
	"testing"
)

// TestHarnessNames runs a package that declares List, Nat and Array: the harness
// around the model must not use them in place of the ones of Lean. It also
// declares the names of the harness, such as goShow and main (issue #868), and
// words that start an element of a do block, such as assert (issue #1529).
func TestHarnessNames(t *testing.T) {
	t.Parallel()
	const cases = 10
	r, err := Run("testdata/harnessnames", Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Unknown) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if r.Calls != 10*cases {
		t.Errorf("%d calls, want %d; skipped %v", r.Calls, 10*cases, r.Skipped)
	}
}

// TestHarnessTypes runs a package whose types and functions have names that the harness uses
// with a state and a heap (issue #868).
func TestHarnessTypes(t *testing.T) {
	t.Parallel()
	r, err := Run("testdata/harnesstypes", Options{LeanDir: needLean(t), Cases: 10, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Unknown)+len(r.Skipped) != 0 || r.Calls != 40 {
		t.Errorf("unexpected results: %+v", r)
	}
}

// TestHarnessAppend checks the error for a package that hides a builtin function that the Go
// test needs.
func TestHarnessAppend(t *testing.T) {
	t.Parallel()
	_, err := Run("testdata/harnessappend", Options{LeanDir: needLean(t), Cases: 2, Seed: 1})
	if err == nil || !strings.HasPrefix(err.Error(), "the package declares append, and the Go test") {
		t.Errorf("error = %v", err)
	}
}

// TestRunLit checks that runLit changes only the literals that it knows.
func TestRunLit(t *testing.T) {
	for _, tt := range []struct{ in, want string }{
		{"(5 : Int64)", "(Int64.ofNat 5)"},
		{"(255 : UInt8)", "(UInt8.ofNat 255)"},
		{"(Int64.ofInt (-9223372036854775808))", "(Int64.ofInt (.negSucc 9223372036854775807))"},
		{"(Int8.ofInt (-1))", "(Int8.ofInt (.negSucc 0))"},
		{"(GoString.ofList [97, 0])", "(diffString' [97, 0])"},
		{"(Slice.ofList [(1 : Int8)] : (Slice Int8))", "(diffSlice' [(Int8.ofNat 1)] : (Slice Int8))"},
		{"(5 : Kind)", "(5 : Kind)"},
		{"(Float.ofBits 0x0000000000000000)", "(Float.ofBits 0x0000000000000000)"},
	} {
		if got := runLit(tt.in); got != tt.want {
			t.Errorf("runLit(%s) = %s, want %s", tt.in, got, tt.want)
		}
	}
}
