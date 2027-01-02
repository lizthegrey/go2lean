package diff

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// TestSwitchCompare runs the cases of testdata/switchcompare in Go and in the
// model: a case of a switch with a tag is the comparison tag == case (issue
// #1142). The inputs of a float have a NaN, which is not equal to itself.
func TestSwitchCompare(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	src, err := os.ReadFile(filepath.Join("..", "translate", "testdata", "switchcompare", "input.go"))
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	for name, src := range map[string]string{"go.mod": "module switchcompare\n\ngo 1.24\n", "input.go": string(src)} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	rep, err := Run(dir, Options{LeanDir: lean, Cases: 40, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, fn := range []string{"Self", "Float", "Float32", "Sentinel", "Struct", "Type", "Use", "Others"} {
		if slices.Contains(rep.Skipped, fn) {
			t.Errorf("%s is skipped", fn)
		}
	}
	if rep.Calls == 0 {
		t.Error("no call was compared")
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	t.Logf("%d calls", rep.Calls)
}
