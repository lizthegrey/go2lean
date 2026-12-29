package main

import (
	"bytes"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestLeanImport runs check on the packages of testdata/leanimport, whose
// contracts call definitions of a Lean module of the user (//lean:import).
// A contract that the code breaks has no proof. A module that changes the
// meaning of the model or of a contract, and not only of the //lean:def
// definitions, is an error, also in a package that calls one with such a module.
// So is a trusted contract that go2lean did not make.
func TestLeanImport(t *testing.T) {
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
	if err := copyDir(filepath.Join(repo, "cmd", "go2lean", "testdata", "leanimport"), mod); err != nil {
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
	// Use this copy of the library, and make the modules a part of the project.
	lf := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	lf = strings.Replace(lf, "roots = [", `roots = ["Bridge", "«my-specs».Table", "Inst", "Coe", "Notation", "Capture", "Cheat", "Evil_gen", "Outer", "Added", "Field", "Measure", "Erase",`, 1)
	if err := writeFile("lakefile.toml", lf); err != nil {
		t.Fatal(err)
	}

	for _, c := range []struct {
		pkg  string
		code int
		want string
	}{
		{"good", 0, "checked 1 contracts, 0 without a proof"},
		{"measure", 0, "checked 2 contracts, 0 without a proof"},
		{"recur", 0, "checked 1 contracts, 0 without a proof"},
		{"broken", 1, "go_verify could not prove this condition"},
		{"cheat", 1, "cheat.F.correct uses [Cheat.trusted]"},
		{"hidden", 1, "hidden.F.correct uses [hidden.F.trusted]"},
		{"direct", 1, "direct.F.correct uses [direct.F.trusted]"},
		{"quoted", 1, "a model cannot import a file that go2lean makes"},
		{"inst", 1, "inst.F is not the same without the modules of //lean:import"},
		{"coe", 1, "coe.F.spec is not the same without the modules of //lean:import"},
		{"minus", 1, "minus.F is not the same without the modules of //lean:import"},
		{"capture", 1, "capture.F is not the same without the modules of //lean:import"},
		{"erase", 1, "erase._F.spec is not the same without the modules of //lean:import"},
		{"field", 1, "is not the same without the modules of //lean:import"},
		{"added", 1, "added.F.trusted is not the same without the modules of //lean:import"},
		{"user", 0, "checked 2 contracts, 0 without a proof"},
		{"between", 0, "checked 1 contracts, 0 without a proof"},
		{"near", 1, "near.F is not the same without the modules of //lean:import"},
		{"far", 1, "far.F is not the same without the modules of //lean:import"},
	} {
		if out, code := go2lean("check", "-no-lock", "./"+c.pkg); code != c.code || !strings.Contains(out, c.want) {
			t.Errorf("check ./%s = %d, want %d and %q in:\n%s", c.pkg, code, c.code, c.want, out)
		}
	}
}
