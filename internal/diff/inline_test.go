package diff

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

func TestModuleParts(t *testing.T) {
	for in, want := range map[string][]string{
		"a.b.b_gen":              {"a", "b", "b_gen"},
		"«go-toml».x.«v2.1_gen»": {"go-toml", "x", "v2.1_gen"},
		"one_gen":                {"one_gen"},
	} {
		if got := moduleParts(in); !slices.Equal(got, want) {
			t.Errorf("moduleParts(%s) = %q, want %q", in, got, want)
		}
	}
}

// TestHarnessModel checks which models the harness has in its text, and that
// the models that a function reaches are found through them.
func TestHarnessModel(t *testing.T) {
	dir := t.TempDir()
	write := func(name, text string) {
		t.Helper()
		file := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write("c-d/c_gen.lean", "import Go2Lean\nopen Std\n\nnamespace m.c\n\n/-- F -/\ndef «at» (n : Nat) := Std.mathErf n\n\n/-- G -/\ndef Skip := Std.mathPow\n\nend m.c\n")
	write("b/b_gen.lean", "import Go2Lean\nimport «c-d».c_gen\n\nnamespace m.b\n\n/-- H -/\npartial def T.H (n : Nat) := m.c.«at» n\n\n/-- I -/\ndef I (n : Nat) := T.H n\n\nend m.b\n")
	gen := "import Go2Lean\nimport b.b_gen\nimport «c-d».c_gen\nopen Go2Lean\n\nnamespace m.a\n\n/-- F -/\ndef F (n : Nat) := m.b.I n\n"

	model, deps, err := harnessModel(dir, gen)
	if err != nil {
		t.Fatal(err)
	}
	last := -1
	for _, w := range []string{"import Go2Lean\n", "set_option compiler.extract_closed false", "namespace m.c\n", "end m.c\n", "namespace m.b\n", "open Go2Lean\n", "namespace m.a\n"} {
		i := strings.Index(model, w)
		if i <= last {
			t.Errorf("%q is at %d, after one at %d, in:\n%s", w, i, last, model)
		}
		last = i
	}
	if strings.Count(model, "import ") != 1 || strings.Count(model, "namespace m.c\n") != 1 {
		t.Errorf("the harness has an import or a model that it should not:\n%s", model)
	}
	res := &translate.Result{Gen: gen, Funcs: []translate.Func{{Name: "F"}}}
	res.Namespace = "m.a"
	if got := modelsReached(res, deps)["F"]; !slices.Equal(got, []string{"Std.mathErf"}) {
		t.Errorf("F reaches %v, want Std.mathErf", got)
	}

	// A module of the user can import the model of b, and a model can be missing:
	// the harness imports them all, and still knows what F reaches.
	for _, m := range []string{"Bridge.Asm", "gone.gone_gen"} {
		model, deps, err = harnessModel(dir, "import "+m+"\n"+gen)
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(model, "import "+m+"\nimport Go2Lean\nimport b.b_gen\n") || strings.Contains(model, "namespace m.b") {
			t.Errorf("with %s, the harness does not import the models:\n%s", m, model)
		}
		if got := modelsReached(res, deps)["F"]; !slices.Equal(got, []string{"Std.mathErf"}) {
			t.Errorf("with %s, F reaches %v, want Std.mathErf", m, got)
		}
	}
}
