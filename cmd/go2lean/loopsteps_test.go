package main

import (
	"bytes"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// TestLoopSteps checks with Lean the measures that go2lean supplies for loops with a step other
// than 1, or that scan (issue #1843). In ends, scans and inner each loop ends, and its measure has a
// proof. In wraps the step can wrap, so that the loop does not end for some input, and each proof
// must fail.
func TestLoopSteps(t *testing.T) {
	checkProofs(t, "loopsteps", []string{"ends", "scans", "inner"}, "wraps", nil)
}

// TestConstTypes checks with Lean the constants in a call that gives no type to them: each
// contract of right is true in Go, and each one of wrong is false (issue #1957).
func TestConstTypes(t *testing.T) {
	checkProofs(t, "consttypes", []string{"right"}, "wrong", []string{"If", "Id", "Fst"})
}

// TestAnyTypes checks with Lean a float, a time.Duration and slices in an any (issue #135).
func TestAnyTypes(t *testing.T) {
	checkProofs(t, "anytypes", []string{"right"}, "wrong", nil)
}

// checkProofs checks the packages of the module testdata/module. In each package of good, each
// contract has a default proof and run-diff finds no difference. In the package bad, the proof of
// each function but those of proved must fail.
func checkProofs(t *testing.T, module string, good []string, bad string, proved []string) {
	t.Helper()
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
	mod := t.TempDir()
	if err := copyDir(filepath.Join(repo, "cmd", "go2lean", "testdata", module), mod); err != nil {
		t.Fatal(err)
	}
	t.Chdir(mod)
	go2lean := func(args ...string) (string, int) {
		t.Helper()
		var out bytes.Buffer
		code := run(args, &out, &out)
		return out.String(), code
	}
	if out, code := go2lean("init"); code != 0 {
		t.Fatalf("init: %s", out)
	}
	// Use this copy of the library in place of the one on GitHub.
	lf := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	if err := writeFile("lakefile.toml", lf); err != nil {
		t.Fatal(err)
	}

	for _, pkg := range good {
		pkg = "./" + pkg
		if out, code := go2lean("check", "-no-lock", pkg); code != 0 || !strings.Contains(out, " contracts, 0 without a proof") {
			t.Errorf("check %s = %d:\n%s", pkg, code, out)
		}
		if out, code := go2lean("run-diff", pkg); code != 0 || !strings.Contains(out, " calls, 0 with different results") {
			t.Errorf("run-diff %s = %d:\n%s", pkg, code, out)
		}
	}
	out, code := go2lean("check", "-no-lock", "./"+bad)
	if code != 1 {
		t.Errorf("check ./%s = %d:\n%s", bad, code, out)
	}
	var want, got []string
	for _, m := range regexp.MustCompile(`(?m)^func (\w+)`).FindAllStringSubmatch(readFile(t, bad+"/"+bad+".go"), -1) {
		if !slices.Contains(proved, m[1]) {
			want = append(want, m[1])
		}
	}
	for _, m := range regexp.MustCompile(`(?m)^\S+: (\w+): the proof of its contract failed`).FindAllStringSubmatch(out, -1) {
		got = append(got, m[1])
	}
	slices.Sort(want)
	slices.Sort(got)
	if len(want) == 0 || !slices.Equal(want, got) {
		t.Errorf("check ./%s: the proofs of %v failed, want %v:\n%s", bad, got, want, out)
	}
}
