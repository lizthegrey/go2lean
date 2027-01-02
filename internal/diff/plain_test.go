package diff

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// The model prints the fields of a value, and does not run its String method.
// fmt runs the method of an element of a slice and of an exported field, so
// the Go side must not leave these to fmt: Swap and Nest had false
// differences.
var plainFiles = map[string]string{
	"go.mod": "module plaindiff\n\ngo 1.24\n",
	"p/p.go": `package p

type Part struct {
	Text string
	Num  uint64
}

func (p Part) String() string { return "part" }

type Color int

func (c Color) String() string { return "color" }

type Doc struct {
	Parts []Part
	Color Color
	id    Color
}

func Nest(n uint64, c Color) Doc { return Doc{[]Part{{"a", n}}, c, c} }

func Pair(p Part) []Part { return []Part{p, p} }

func First(ps []Part) {
	if len(ps) > 0 {
		ps[0].Num = 7
	}
}
`,
}

func TestPlain(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	dir := t.TempDir()
	for name, src := range plainFiles {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	rep, err := Run(filepath.Join(dir, "p"), Options{LeanDir: lean, Cases: 20, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, fn := range []string{"Nest", "Pair", "First"} {
		if slices.Contains(rep.Skipped, fn) {
			t.Errorf("%s is skipped", fn)
		}
	}
	if rep.Calls < 60 {
		t.Errorf("%d calls, want 60 or more", rep.Calls)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	for _, m := range rep.Failed {
		t.Errorf("failed: %v", m)
	}
}
