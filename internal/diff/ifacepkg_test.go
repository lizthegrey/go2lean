package diff

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// A call and a defer of a method of an interface of another package agree with Go, also if the
// value is nil (issue #1856). The program is the one of TestInterfaceOfAnotherPackage.
func TestInterfaceOfAnotherPackageDiff(t *testing.T) {
	t.Parallel()
	lib, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	mod := t.TempDir()
	write := func(name, text string) {
		t.Helper()
		p := filepath.Join(mod, name)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	for _, name := range []string{"go.mod", "lib/lib.go", "app/app.go"} {
		b, err := os.ReadFile(filepath.Join("..", "translate", "testdata", "ifacepkg", name))
		if err != nil {
			t.Fatal(err)
		}
		write(name, string(b))
	}
	dep, err := translate.Dir(filepath.Join(mod, "lib"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	write("lib/lib_gen.lean", dep.Gen)
	write("lakefile.toml", fmt.Sprintf("name = \"ifacepkg\"\n\n[[require]]\nname = \"go2lean\"\npath = %q\n\n[[lean_lib]]\nname = \"Verify\"\nsrcDir = \".\"\nroots = [%q]\n", filepath.ToSlash(lib), dep.GenModule))
	toolchain, err := os.ReadFile(filepath.Join(lib, "lean-toolchain"))
	if err != nil {
		t.Fatal(err)
	}
	write("lean-toolchain", string(toolchain))
	build := exec.Command("lake", "build", dep.GenModule)
	build.Dir = mod
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("lake build: %v\n%s", err, out)
	}
	r, err := Run(filepath.Join(mod, "app"), Options{LeanDir: mod, Cases: 4, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed)+len(r.Unknown) != 0 || r.Calls == 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
}
