package diff

import (
	"path/filepath"
	"testing"
)

func TestStringSliceSort(t *testing.T) {
	const cases = 30
	r, err := Run(filepath.Join("testdata", "stringslicesort"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 4*cases || len(r.Skipped) != 0 || len(r.Unknown) != 0 || len(r.Mismatches) != 0 {
		t.Fatalf("%d calls, skipped %v, unknown %v, mismatches %v", r.Calls, r.Skipped, r.Unknown, r.Mismatches)
	}
}
