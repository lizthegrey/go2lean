package diff

import (
	"path/filepath"
	"slices"
	"testing"
)

// A proof knows nothing of the text of fmt.Sprintf(format, args...) (issue
// #1630): the proof of each function Bad… fails, and no other.
func TestFmtArgsProof(t *testing.T) {
	t.Parallel()
	badProofs(t, "fmtargsproof", 4)
}

// A panic from indexing the stand-in is unknown (#660).
func TestSprintlnInput(t *testing.T) {
	r, err := Run(filepath.Join("testdata", "sprintln"), Options{LeanDir: needLean(t), Cases: 1, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 2 || len(r.Skipped) != 0 || len(r.Mismatches) != 0 || len(r.Unknown) != 2 {
		t.Fatalf("calls %d, skipped %v, mismatches %v, unknown %v", r.Calls, r.Skipped, r.Mismatches, r.Unknown)
	}
	for _, u := range r.Unknown {
		if !slices.Contains(u.Placeholders, "sprintlnBody") {
			t.Fatalf("missing line input: %+v", u)
		}
		switch u.Call {
		case "Last()":
			if u.Go != "10" || u.Lean != "10" {
				t.Fatalf("missing newline: %+v", u)
			}
		case "Second()":
			if u.Go != "98" || u.Lean != "panic" {
				t.Fatalf("expected stand-in panic: %+v", u)
			}
		default:
			t.Fatal(u)
		}
	}
}
