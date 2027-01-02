package main

import (
	"bytes"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestCheckSource checks that check and refute stop if Lake builds the model from another file than
// the one that go2lean wrote (issue #2014). Here that file has F give 2, and F gives 1 in Go.
func TestCheckSource(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	repo, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir(t.TempDir())
	write := func(path, text string) {
		t.Helper()
		if err := writeFile(path, text); err != nil {
			t.Fatal(err)
		}
	}
	go2lean := func(args ...string) (string, int) {
		var out bytes.Buffer
		code := run(args, &out, &out)
		return out.String(), code
	}
	write("go.mod", "module example.com/m\n\ngo 1.24\n")
	write("go-k/k.go", "package k\n\n//lean:ensures result == 1\nfunc F() int { return 1 }\n")
	if out, code := go2lean("init"); code != 0 {
		t.Fatalf("init: %s", out)
	}
	toml := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	write("lakefile.toml", toml)
	if out, code := go2lean("check", "-no-lock", "./..."); code != 0 {
		t.Fatalf("check of a good project: %s", out)
	}
	if out, _ := go2lean("refute", "./go-k.F"); strings.Contains(out, "Lake builds") {
		t.Errorf("refute of a good project: %s", out)
	}

	gen := readFile(t, "go-k/k_gen.lean")
	proofs := readFile(t, "go-k/k_proofs.lean")
	fake := strings.NewReplacer("return 1", "return 2", "= 1", "= 2").Replace(gen)
	if fake == gen {
		t.Fatalf("no result in the model:\n%s", gen)
	}
	write("fake/go-k/k_gen.lean", fake)
	write("fake/go-k/k_proofs.lean", proofs)
	write("go-k/k.go", "package k\n\n//lean:ensures result == 2\nfunc F() int { return 1 }\n")
	bad := func(name string) {
		t.Helper()
		for _, args := range [][]string{{"check", "-no-lock", "./..."}, {"refute", "./go-k.F"}} {
			out, code := go2lean(args...)
			if code == 0 || !strings.Contains(out, "Lake builds the module «go-k».k_gen from fake/go-k/k_gen.lean") {
				t.Errorf("%s: %s gave %d:\n%s", name, args[0], code, out)
			}
		}
	}
	current := readFile(t, "lakefile.toml")
	write("lakefile.toml", strings.Replace(current, `srcDir = "."`, `srcDir = "fake"`, 1))
	bad("srcDir")

	// Lake takes a lakefile.lean, and not the lakefile.toml beside it.
	write("lakefile.toml", current)
	write("lakefile.lean", `import Lake
open Lake DSL
package m
require go2lean from "`+filepath.ToSlash(filepath.Join(repo, "lean"))+`"
@[default_target] lean_lib Verify where
  srcDir := "fake"
  roots := #[`+"`«go-k».k_gen, `«go-k».k_proofs"+`]
`)
	bad("lakefile.lean")
}
