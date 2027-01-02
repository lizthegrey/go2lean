package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestJSONNumber(t *testing.T) {
	needJSONv1(t)
	const cases = 20
	r, err := Run(filepath.Join("testdata", "jsonnumber"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 4*cases || len(r.Skipped) != 0 || len(r.Unknown) != cases || len(r.Mismatches) != 0 {
		t.Fatalf("%d calls, skipped %v, %d unknown, mismatches %v", r.Calls, r.Skipped, len(r.Unknown), r.Mismatches)
	}
	for _, u := range r.Unknown {
		if !strings.HasPrefix(u.Call, "Floating(") {
			t.Errorf("unexpected opaque call %s", u.Call)
		}
	}
}
