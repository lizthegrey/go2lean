package diff

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// checkLeanFiles runs lean/scripts/CheckFiles.lean, which elaborates the files
// in one process, and gives the files with an error, and the output. A file
// that the script does not say is ok has an error.
func checkLeanFiles(t *testing.T, files []string) (bad []string, out string) {
	t.Helper()
	cmd := exec.Command("lake", append([]string{"env", "lean", "--run", "scripts/CheckFiles.lean"}, files...)...)
	cmd.Dir = needLean(t)
	b, err := cmd.CombinedOutput()
	out = string(b)
	lines := strings.Split(out, "\n")
	for _, f := range files {
		if !slices.Contains(lines, "ok "+f) {
			bad = append(bad, f)
		}
	}
	if (err == nil) != (len(bad) == 0) {
		t.Errorf("CheckFiles.lean: %v, with %d bad files:\n%s", err, len(bad), out)
	}
	return bad, out
}

// TestGoldensBuild builds the Lean output of each golden test of the
// translator (internal/translate/testdata/*/expected.lean). TestGolden
// compares the output as text, so a golden whose output does not build
// went unseen: osmodels had `fmtArg "int" 1`, a Nat (issue #141).
func TestGoldensBuild(t *testing.T) {
	t.Parallel()
	needLean(t)
	files, err := filepath.Glob(filepath.Join("..", "translate", "testdata", "*", "expected.lean"))
	if err != nil {
		t.Fatal(err)
	}
	if len(files) == 0 {
		t.Fatal("no golden outputs")
	}
	files = slices.DeleteFunc(files, func(f string) bool {
		src, err := os.ReadFile(f)
		// A model with this line needs the modules of //lean:import:
		// TestLeanImport builds it.
		return err == nil && strings.Contains(string(src), "\ngo_check_imports [")
	})
	for i, f := range files {
		if files[i], err = filepath.Abs(f); err != nil {
			t.Fatal(err)
		}
	}
	if bad, out := checkLeanFiles(t, files); len(bad) > 0 {
		t.Errorf("the output of %d goldens does not build: %q\n%s", len(bad), bad, out)
	}
}

// TestCheckFiles tests the script of TestGoldensBuild: it must find an error
// of each kind, and a file must not see what a file before it declares.
func TestCheckFiles(t *testing.T) {
	t.Parallel()
	needLean(t)
	dir := t.TempDir()
	var files, want []string
	for i, f := range []struct {
		src string
		ok  bool
	}{
		{"import Go2Lean\nnamespace P\ndef a : Nat := 1\nnotation \"leaks\" => 1\ninstance : Inhabited (Nat → Empty → Nat) := ⟨fun n _ => n⟩\n@[simp] theorem s : a = 1 := rfl\nend P\n", true},
		// The same names again, with other types.
		{"import Go2Lean\nnamespace P\ndef a : String := \"x\"\ntheorem s : a = \"x\" := rfl\nend P\n", true},
		// What the first file declares.
		{"import Go2Lean\n#check P.a\n", false},
		{"import Go2Lean\ndef b : Nat := leaks\n", false},
		{"import Go2Lean\nexample : P.a = 1 := by simp\n", false},
		// An option of the file before it: autoImplicit is true if no file sets it.
		{"import Go2Lean\nset_option autoImplicit false\ndef c (x : α) : α := x\n", false},
		{"import Go2Lean\ndef c (x : α) : α := x\n", true},
		{"import Go2Lean\ndef d : Nat := \"x\"\n", false},
		{"import Go2Lean\ntheorem e : 1 = 2 := by decide\n", false},
		{"import Go2Lean\ntheorem f : 1 = 1 := by\n", false},
		{"import Go2Lean\ndef g : Nat := 1\ndef g : Nat := 2\n", false},
		{"import Go2Lean\ndef h : Nat := 1\n)", false},
		{"import Go2Lean.NoSuchModule\ndef i : Nat := 1\n", false},
		{"def j : Nat := Go2Lean.loopBound\n", false}, // no import
		{"import Go2Lean\n#eval (throw (IO.userError \"k\") : IO Unit)\n", false},
		{"import Go2Lean\nimport Go2Lean.Proofs.Utf8\ndef l : Nat := Go2Lean.loopBound\n", true},
		{"import Go2Lean\ndef m : Nat := Go2Lean.loopBound\n", true},
	} {
		file := filepath.Join(dir, fmt.Sprintf("f%d.lean", i))
		if err := os.WriteFile(file, []byte(f.src), 0o644); err != nil {
			t.Fatal(err)
		}
		files = append(files, file)
		if !f.ok {
			want = append(want, file)
		}
	}
	if bad, out := checkLeanFiles(t, files); !slices.Equal(bad, want) {
		t.Errorf("the files with an error are %q, want %q:\n%s", bad, want, out)
	}
}
