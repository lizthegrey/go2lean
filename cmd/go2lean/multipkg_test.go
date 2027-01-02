package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestMultiPkg runs go2lean on the module in testdata/multipkg, whose
// packages use each other (issue #146). A use of a type or a function that
// the model of the other package leaves out is an error of gen, with the
// reason, not Lean that does not build. check and refute of one package
// make the models of the packages of the module that it imports.
func TestMultiPkg(t *testing.T) {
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
	if err := copyDir(filepath.Join(repo, "cmd", "go2lean", "testdata", "multipkg"), mod); err != nil {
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

	// a.Conn has a channel, so the model of a leaves it out, and its
	// method N. Each use in b is an error at the use, with the reason.
	out, code := go2lean("gen", "./b")
	for _, w := range []string{
		"b.go:8:9: unsupported: a.Conn is left out of the model of package example.com/multipkg/a (a.go:7:6: unsupported: channels)",
		"b.go:14:45: unsupported: a.Conn.N is left out of the model of package example.com/multipkg/a (a.go:13:9: it uses Conn, which is left out (a.go:7:6: unsupported: channels))",
		"Make it translate in package a, or use it only in the bodies of functions with //lean:trusted",
	} {
		if code != 1 || !strings.Contains(out, w) {
			t.Errorf("gen ./b = %d: no %q in:\n%s", code, w, out)
		}
	}
	if _, err := os.Stat("b/b_gen.lean"); err == nil {
		t.Errorf("gen ./b wrote b/b_gen.lean")
	}
	// A package with no contracts is translated for what its importers
	// reach (issue #355): Never does not translate, so the model leaves it
	// out, and a use of it is an error with the reason.
	out, code = go2lean("gen", "./usesstrict")
	if w := "usesstrict.go:10:29: unsupported: strict.Never is left out of the model of package example.com/multipkg/strict (strict.go:10:1: unsupported: channels)"; code != 1 || !strings.Contains(out, w) {
		t.Errorf("gen ./usesstrict = %d: no %q in:\n%s", code, w, out)
	}
	// Bad is left out because it uses Helper, which has no model.
	out, code = go2lean("gen", "./usesreachbad")
	if w := "usesreachbad.go:10:30: unsupported: reach.Bad is left out of the model of package example.com/multipkg/reach"; code != 1 || !strings.Contains(out, w) {
		t.Errorf("gen ./usesreachbad = %d: no %q in:\n%s", code, w, out)
	}
	// The reproducer of #355: Helper has no model and nothing reached
	// uses it, so the model of reach has Double, and builds.
	out, code = go2lean("gen", "./usesreach")
	if code != 0 {
		t.Fatalf("gen ./usesreach = %d:\n%s", code, out)
	}
	// And the Lean models of both build.
	out, code = go2lean("check", "./usesreachok")
	if code != 0 || !strings.Contains(out, "checked 1 contracts") {
		t.Fatalf("check ./usesreachok = %d:\n%s", code, out)
	}
	if g := readFile(t, "reach/reach_gen.lean"); strings.Contains(g, "Helper") || !strings.Contains(g, "Double") {
		t.Errorf("reach/reach_gen.lean should have Double and not Helper:\n%s", g)
	}
	// Named by the command, the package has no contracts: it is strict.
	out, code = go2lean("gen", "./reach")
	if code != 1 || !strings.Contains(out, "os/exec.Cmd.Run has no model") {
		t.Errorf("gen ./reach = %d: want the error of Helper:\n%s", code, out)
	}

	// check of c makes the model of a, which c imports, and builds it.
	out, code = go2lean("check", "./c")
	if code != 0 || !strings.Contains(out, "checked 1 contracts, 0 without a proof") {
		t.Fatalf("check ./c = %d:\n%s", code, out)
	}
	for _, f := range []string{"a/a_gen.lean", "a/a_proofs.lean"} {
		if _, err := os.Stat(f); err != nil {
			t.Errorf("check ./c did not make %s: %v", f, err)
		}
	}
	if lf := readFile(t, "lakefile.toml"); !strings.Contains(lf, `"a.a_gen",`) {
		t.Errorf("lakefile.toml has no root a.a_gen:\n%s", lf)
	}

	// An instance of a generic struct of another package (issue #146).
	out, code = go2lean("check", "./usegens")
	if code != 0 || !strings.Contains(out, "checked 2 contracts, 0 without a proof") {
		t.Fatalf("check ./usegens = %d:\n%s", code, out)
	}

	// Instances of the generic named types of another package that are not
	// structs, and calls of their methods.
	out, code = go2lean("check", "-no-lock", "./usenamed")
	if code != 0 || !strings.Contains(out, "checked 3 contracts, 0 without a proof") {
		t.Fatalf("check ./usenamed = %d:\n%s", code, out)
	}
	out, code = go2lean("run-diff", "./usenamed")
	if code != 0 || !strings.Contains(out, " calls, 0 with different results") || strings.Contains(out, "skipped") {
		t.Errorf("run-diff ./usenamed = %d:\n%s", code, out)
	}

	// A sentinel or an error type of a package in a directory named as a
	// package of the standard library is not that package's (issue #776).
	out, code = go2lean("check", "-no-lock", "./io", "./flag", "./bufio", "./strconv", "./sub/sent")
	if code != 0 || !strings.Contains(out, "checked 9 contracts, 0 without a proof") {
		t.Fatalf("check of the std-named packages = %d:\n%s", code, out)
	}
	if gen := readFile(t, "io/myio_gen.lean"); !strings.Contains(gen, `errorsSentinel "example.com/multipkg/io.EOF"`) {
		t.Errorf("the identity of myio.EOF is not its import path:\n%s", gen)
	}
	if gen := readFile(t, "strconv/mystrconv_gen.lean"); !strings.Contains(gen, `name := "example.com/multipkg/strconv.NumError"`) {
		t.Errorf("the identity of mystrconv.NumError is not its import path:\n%s", gen)
	}

	// A sentinel of another package is the constant of its model, with
	// the same identity (issue #146): the proofs of usesent go through.
	out, code = go2lean("check", "-no-lock", "./usesent")
	if code != 0 || !strings.Contains(out, "checked 4 contracts, 0 without a proof") {
		t.Fatalf("check ./usesent = %d:\n%s", code, out)
	}

	// A struct of another package with a field that the model leaves out (issue #1789): the
	// other fields can be used, and a place that can see that one is an error.
	out, code = go2lean("check", "-no-lock", "./useomits")
	if code != 0 || !strings.Contains(out, "checked 6 contracts, 0 without a proof") || !strings.Contains(out, "note: the model leaves out the field S.Out (") {
		t.Fatalf("check ./useomits = %d:\n%s", code, out)
	}
	out, code = go2lean("run-diff", "./useomits")
	if code != 0 || !strings.Contains(out, ": 80 calls, 0 with different results") || strings.Count(out, "skipped") != 4 || strings.Count(out, "the model leaves out a field of a struct in") != 4 {
		t.Errorf("run-diff ./useomits = %d:\n%s", code, out)
	}
	out, code = go2lean("refute", "./useomits.Next", "omits.S{N: 1}")
	if code != 1 || !strings.Contains(out, "the model leaves out a field of a struct in") {
		t.Errorf("refute ./useomits.Next = %d:\n%s", code, out)
	}
	out, code = go2lean("gen", "./badomits")
	if code != 1 {
		t.Errorf("gen ./badomits = %d:\n%s", code, out)
	}
	for _, line := range []string{"7", "9", "11", "13", "15", "17", "19", "21", "23", "25"} {
		if !regexp.MustCompile(`badomits\.go:` + line + `:\d+: unsupported: .*(issue #1789|omits\.S\.Writes is left out|omits\.Kids)`).MatchString(out) {
			t.Errorf("gen ./badomits: no error for line %s in:\n%s", line, out)
		}
	}

	// A concurrent program has the fields from the Go types, so a field with no model that it
	// does not use is no error (issue #1853).
	if out, code = go2lean("check", "-no-lock", "./sysomits"); code != 0 {
		t.Errorf("check ./sysomits = %d:\n%s", code, out)
	}

	// A function of another package as a value.
	out, code = go2lean("check", "-no-lock", "./usecmps")
	if code != 0 || !strings.Contains(out, " contracts, 0 without a proof") {
		t.Errorf("check ./usecmps = %d:\n%s", code, out)
	}
	out, code = go2lean("run-diff", "./usecmps")
	if code != 0 || !strings.Contains(out, " calls, 0 with different results") {
		t.Errorf("run-diff ./usecmps = %d:\n%s", code, out)
	}
	out, code = go2lean("gen", "./badcmps")
	if code != 1 {
		t.Errorf("gen ./badcmps = %d:\n%s", code, out)
	}
	for _, line := range []string{"6", "8", "10", "12", "14", "16", "18", "20", "25"} {
		if !strings.Contains(out, "badcmps.go:"+line+":") {
			t.Errorf("gen ./badcmps: no error for line %s in:\n%s", line, out)
		}
	}

	// go_verify unfolds the constant variables of another package.
	out, code = go2lean("check", "-no-lock", "./uselimits")
	if code != 0 || !strings.Contains(out, "checked 9 contracts, 0 without a proof") {
		t.Fatalf("check ./uselimits = %d:\n%s", code, out)
	}

	// An error variable whose value is another sentinel has its identity (issue #784).
	out, code = go2lean("check", "-no-lock", "./usealias")
	if code != 0 || !strings.Contains(out, "checked 5 contracts, 0 without a proof") {
		t.Fatalf("check ./usealias = %d:\n%s", code, out)
	}
	out, code = go2lean("run-diff", "./usealias")
	if code != 0 || !strings.Contains(out, " calls, 0 with different results") || strings.Contains(out, "skipped") {
		t.Errorf("run-diff ./usealias = %d:\n%s", code, out)
	}

	// Across packages too, a sentinel of a package in a directory io is
	// not io.EOF (issue #776).
	out, code = go2lean("check", "-no-lock", "./useio")
	if code != 0 || !strings.Contains(out, "checked 2 contracts, 0 without a proof") {
		t.Fatalf("check ./useio = %d:\n%s", code, out)
	}

	// refute of d, with no model of a yet: it makes it too.
	for _, f := range []string{"a/a_gen.lean", "a/a_proofs.lean"} {
		if err := os.Remove(f); err != nil {
			t.Fatal(err)
		}
	}
	out, code = go2lean("refute", "./d.Next", "150")
	if code != 0 || !strings.Contains(out, "Lean proved Next.refuted : ¬ Next.spec, by decide.") {
		t.Errorf("refute ./d.Next 150 = %d:\n%s", code, out)
	}

	// refute and run-diff of a package whose struct has fields of a struct
	// of another package, and whose function takes a named type of it
	// (issue #146): the Lean side prints them, the Go side imports the
	// package, and a literal can name its types.
	// The contract holds, so refute fails (1) and says so.
	out, code = go2lean("refute", "./usebox.Area", "Pair{A: shapes.Box{W: 2, H: 3}}")
	if code != 1 || !strings.Contains(out, "it is not a counterexample") || !strings.Contains(out, "Lean: 6") || !strings.Contains(out, "Go:   6") {
		t.Errorf("refute ./usebox.Area = %d:\n%s", code, out)
	}
	out, code = go2lean("refute", "./usebox.Sides", "shapes.Kind(3)")
	if code != 0 || !strings.Contains(out, "Lean proved Sides.refuted : ¬ Sides.spec, by decide.") || !strings.Contains(out, "Go:   3") {
		t.Errorf("refute ./usebox.Sides = %d:\n%s", code, out)
	}
	out, code = go2lean("run-diff", "./usebox")
	if code != 0 || !strings.Contains(out, "0 with different results") {
		t.Errorf("run-diff ./usebox = %d:\n%s", code, out)
	}

	// A function that the test does not call, with a struct that it cannot
	// print, does not stop the others.
	out, code = go2lean("refute", "./regr.Next", "4")
	if code != 0 || !strings.Contains(out, "Lean proved Next.refuted : ¬ Next.spec, by decide.") {
		t.Errorf("refute ./regr.Next 4 = %d:\n%s", code, out)
	}
	out, code = go2lean("refute", "./typeuse.Mid", "typemid.M{N: 2}")
	if !strings.Contains(out, "is not a counterexample") || !strings.Contains(out, "Go:   {{1 0} 2}") || !strings.Contains(out, "Lean: {{1 0} 2}") {
		t.Errorf("refute ./typeuse.Mid = %d:\n%s", code, out)
	}
	out, code = go2lean("refute", "./typeskip.Hidden", "typebox.Hidden{B: 1}")
	if code == 0 || !strings.Contains(out, "the Go test cannot write a value of the type typebox.Hidden") {
		t.Errorf("refute ./typeskip.Hidden = %d:\n%s", code, out)
	}
	// run-diff does not make or build the models of the other packages.
	pkgs := []string{"regs", "nest", "v2", "same", "anyq", "anyuse", "anynowrite", "anyinfield", "movesuse", "typeuse", "typeskip"}
	build := []string{"build"}
	for _, p := range pkgs {
		if out, code := go2lean("gen", "./"+p); code != 0 {
			t.Fatalf("gen ./%s = %d:\n%s", p, code, out)
		}
		build = append(build, p+"."+p+"_gen")
	}
	if out, err := exec.Command("lake", build...).CombinedOutput(); err != nil {
		t.Fatalf("lake %s: %v\n%s", strings.Join(build, " "), err, out)
	}
	for _, p := range pkgs {
		out, code := go2lean("run-diff", "-cases", "8", "./"+p)
		// Of the calls of anyuse, only those that ask if a type of another package
		// implements an interface have a result that the model does not know.
		if p == "anyuse" && (!strings.Contains(out, "model unknown (dynImplements)") || strings.Count(out, "model unknown (") != 1) {
			t.Errorf("run-diff ./anyuse = %d:\n%s", code, out)
		}
		if code != 0 || !strings.Contains(out, " calls, 0 with different results") || strings.Contains(out, ": 0 calls") {
			t.Errorf("run-diff ./%s = %d:\n%s", p, code, out)
		}
		if skipped := strings.Contains(out, "skipped"); skipped != (p == "regs" || p == "anyq" || p == "typeskip") {
			t.Errorf("run-diff ./%s: skipped = %v:\n%s", p, skipped, out)
		}
		// 9 functions with types that the test can make, and 2 of 4.
		if want := map[string]string{"typeuse": ": 72 calls,", "typeskip": ": 32 calls,"}[p]; !strings.Contains(out, want) {
			t.Errorf("run-diff ./%s: want %q:\n%s", p, want, out)
		}
		if p == "typeskip" && (strings.Count(out, "the Go test cannot write a value of the type typebox.") != 2 ||
			strings.Count(out, "the Lean side has no name for a type in typebox.Tag[") != 2) {
			t.Errorf("run-diff ./typeskip: want two functions skipped with each reason:\n%s", out)
		}
	}

	// The results that the packages of an import do not know are unknown at each
	// call (issues #761, #812). The harness has the text of their models, so they
	// need no build.
	if out, code := go2lean("gen", "./opaqueuse"); code != 0 {
		t.Fatalf("gen ./opaqueuse = %d:\n%s", code, out)
	}
	out, code = go2lean("run-diff", "-cases", "8", "-coverage", "./opaqueuse")
	for _, w := range []string{
		"./opaqueuse: 48 calls, 0 with different results, 40 with a result that the model does not know",
		"model unknown (erfValue): 24 calls",
		"model unknown (unstableSortTieOrder): 16 calls",
	} {
		if code != 0 || !strings.Contains(out, w) {
			t.Errorf("run-diff ./opaqueuse = %d: no %q in:\n%s", code, w, out)
		}
	}
	for _, w := range []string{`Std\.mathErf +24 +0 +24 +0`, `Std\.sortSlice +16 +0 +16 +0`} {
		if !regexp.MustCompile(w).MatchString(out) {
			t.Errorf("run-diff -coverage ./opaqueuse: no %q in:\n%s", w, out)
		}
	}

	// An error type that the model leaves out does not stop the run (issue #719).
	out, code = go2lean("run-diff", "-cases", "8", "./errgone")
	if code != 0 || !strings.Contains(out, "./errgone: 24 calls, 0 with different results") {
		t.Errorf("run-diff ./errgone = %d:\n%s", code, out)
	}
	for _, f := range []string{"Make", "MakeIn", "Write"} {
		if !strings.Contains(out, "skipped "+f+":") {
			t.Errorf("run-diff ./errgone: %s is not skipped:\n%s", f, out)
		}
	}
}
