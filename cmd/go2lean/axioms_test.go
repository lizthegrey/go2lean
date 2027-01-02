package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// axiomCheck gives the script of the axiom check, a directory for modules, and a
// function that runs lean with the modules of the directory.
func axiomCheck(t *testing.T) (script, dir string, lean func(args ...string) (string, error)) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	script, err := filepath.Abs("assets/CheckAxioms.lean")
	if err != nil {
		t.Fatal(err)
	}
	dir = t.TempDir()
	return script, dir, func(args ...string) (string, error) {
		cmd := exec.Command("lean", args...)
		cmd.Dir = "../../lean" // It has the lean-toolchain file.
		cmd.Env = append(os.Environ(), "LEAN_PATH="+dir)
		out, err := cmd.CombinedOutput()
		return string(out), err
	}
}

// buildAxioms builds a file of testdata/axioms as a module in dir.
func buildAxioms(t *testing.T, dir, module string, lean func(args ...string) (string, error)) {
	src, err := filepath.Abs("testdata/axioms/" + module + ".lean")
	if err != nil {
		t.Fatal(err)
	}
	if out, err := lean("-R", filepath.Dir(src), "-o", filepath.Join(dir, module+".olean"), src); err != nil {
		t.Fatalf("lean %s.lean: %v\n%s", module, err, out)
	}
}

// TestCheckContracts runs the axiom check on constants that have the name of the
// proof of a contract and do not prove it (issue #1300).
func TestCheckContracts(t *testing.T) {
	script, dir, lean := axiomCheck(t)
	buildAxioms(t, dir, "Contracts", lean)
	out, err := lean("--run", script, "Contracts")
	if err == nil {
		t.Errorf("the check passed:\n%s", out)
	}
	want := []string{
		"Contracts.bad_axiom.spec has no proof: Contracts.bad_axiom.correct is not a theorem",
		"Contracts.bad_def.spec has no proof: Contracts.bad_def.correct is not a theorem",
		"Contracts.bad_levels.spec has no proof: Contracts.bad_levels.correct has other universe levels",
		"Contracts.bad_none.spec has no proof Contracts.bad_none.correct",
		"Contracts.bad_opaque.spec has no proof: Contracts.bad_opaque.correct is not a theorem",
		"Contracts.bad_other.spec has no proof: Contracts.bad_other.correct is a theorem with another statement",
		"_2fa.F.correct uses [sorryAx]",
	}
	got := regexp.MustCompile(`(?m)^\S+ (?:has no proof|uses \[).*$`).FindAllString(out, -1)
	slices.Sort(got)
	if !slices.Equal(got, want) {
		t.Errorf("the check reports\n%s\nwant\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
	if w := "checked 10 contracts, 6 without a proof"; !strings.Contains(out, w) {
		t.Errorf("no %q in:\n%s", w, out)
	}
}

// TestCheckReplay runs the axiom check on a proof that uses a theorem of another
// file, which the kernel did not check (issue #1300).
func TestCheckReplay(t *testing.T) {
	script, dir, lean := axiomCheck(t)
	for _, m := range []string{"Base", "Other", "Skip", "UsesSkip"} {
		buildAxioms(t, dir, m, lean)
	}
	out, err := lean("--run", script, "UsesSkip")
	if err == nil {
		t.Errorf("the check passed:\n%s", out)
	}
	for _, w := range []string{
		"the kernel of Lean rejects a declaration of the project: while replaying declaration 'skipped'",
		// The check knows nothing of a file that the kernel rejects.
		"checked 2 contracts, 2 without a proof",
	} {
		if !strings.Contains(out, w) {
			t.Errorf("no %q in:\n%s", w, out)
		}
	}
	if n := strings.Count(out, "the kernel of Lean rejects"); n != 1 {
		t.Errorf("%d errors of the kernel, want 1:\n%s", n, out)
	}
	// A file with no contract fails too.
	if out, err := lean("--run", script, "Skip"); err == nil {
		t.Errorf("the check of Skip passed:\n%s", out)
	}
}

// TestCheckGroups runs the axiom check on files that do not import each other: each
// has an environment of its own (issue #1554).
func TestCheckGroups(t *testing.T) {
	script, dir, lean := axiomCheck(t)
	for _, m := range []string{"Base", "Other", "Right", "SameGood", "SameBad"} {
		buildAxioms(t, dir, m, lean)
	}
	if out, err := lean("--run", script, "Right"); err != nil || !strings.Contains(out, "checked 1 contracts, 0 without a proof") {
		t.Errorf("the check of a right proof: %v\n%s", err, out)
	}
	// Both files have a theorem `same`. The order of the files must not matter.
	for _, order := range [][]string{{"Right", "SameGood", "SameBad"}, {"SameBad", "SameGood", "Right"}} {
		out, err := lean(append([]string{"--run", script}, order...)...)
		if err == nil {
			t.Errorf("%q: the check passed:\n%s", order, out)
		}
		for _, w := range []string{"J.correct uses [sorryAx]\n", "same uses [sorryAx]\n", "checked 4 theorems, 2 with sorry", "checked 3 contracts, 0 without a proof"} {
			if !strings.Contains(out, w) {
				t.Errorf("%q: no %q in:\n%s", order, w, out)
			}
		}
		if strings.Contains(out, "I.correct uses") || strings.Contains(out, "H.correct uses") {
			t.Errorf("%q: an error for a right proof:\n%s", order, out)
		}
	}
}

// TestCheckSameName runs the axiom check on two files that have one name for two
// things: one defines the contract of the other again, or has an axiom with the name
// of its trusted contract. Lean cannot import both, and the check does not import them.
func TestCheckSameName(t *testing.T) {
	script, dir, lean := axiomCheck(t)
	for _, m := range []string{"Base", "Contract_gen", "SpecAgain", "AxiomAgain"} {
		buildAxioms(t, dir, m, lean)
	}
	for again, name := range map[string]string{"SpecAgain": "P.F.spec", "AxiomAgain": "P.X.trusted"} {
		for _, order := range [][]string{{"Contract_gen", again}, {again, "Contract_gen"}} {
			out, err := lean(append([]string{"--run", script, "--generated", "Contract_gen"}, order...)...)
			if w := "two modules of the project have the name " + name; err == nil || !strings.Contains(out, w) {
				t.Errorf("%q: %v, want %q in:\n%s", order, err, w, out)
			}
		}
	}
}

// TestCheckAxioms runs the axiom check on testdata/axioms/Axioms.lean. The
// check walks what many theorems use one time only, so the file has theorems
// that a wrong way to share the walk does not report.
func TestCheckAxioms(t *testing.T) {
	src, err := filepath.Abs("testdata/axioms/Axioms.lean")
	if err != nil {
		t.Fatal(err)
	}
	script, dir, lean := axiomCheck(t)
	// Axioms_gen has the name of a file that go2lean makes, and Axioms has not.
	for _, m := range []string{"Axioms_gen", "Axioms"} {
		if out, err := lean("-R", filepath.Dir(src), "-o", filepath.Join(dir, m+".olean"), src); err != nil {
			t.Fatalf("lean Axioms.lean: %v\n%s", err, out)
		}
	}
	// In a file that a person wrote, F.trusted is an axiom like any other: it
	// permits no theorem, and is not the proof of F.spec.
	byHand, err := lean("--run", script, "Axioms")
	if err == nil {
		t.Errorf("the check permits a trusted contract that go2lean did not make:\n%s", byHand)
	}
	for _, w := range []string{
		"Axioms.ok_trusted uses [Axioms.F.trusted]\n",
		"Axioms.F.spec has no proof Axioms.F.correct\n",
	} {
		if !strings.Contains(byHand, w) {
			t.Errorf("no %q in:\n%s", w, byHand)
		}
	}
	// The name of the module is not enough if the command names the models.
	if out, _ := lean("--run", script, "--generated", "p.p_gen", "Axioms_gen"); !strings.Contains(out, "Axioms.ok_trusted uses [Axioms.F.trusted]\n") {
		t.Errorf("the check permits a trusted contract of a module that is not a model:\n%s", out)
	}
	out, err := lean("--run", script, "--generated", "Axioms_gen", "Axioms_gen")
	if err == nil {
		t.Errorf("the check passed:\n%s", out)
	}
	// Lean makes these two theorems for the inductive type.
	want := []string{"Cycle.leaf.sizeOf_spec", "Cycle.plain.sizeOf_spec"}
	var got []string
	for _, m := range regexp.MustCompile(`(?m)^theorem (bad_\w+)`).FindAllStringSubmatch(readFile(t, src), -1) {
		want = append(want, m[1])
	}
	for _, m := range regexp.MustCompile(`(?m)^Axioms\.(\S+) uses \[.*(?:Axioms\.extra|sorryAx).*\]$`).FindAllStringSubmatch(out, -1) {
		got = append(got, m[1])
	}
	slices.Sort(want)
	slices.Sort(got)
	if !slices.Equal(got, want) {
		t.Errorf("the check reports\n%q, want\n%q:\n%s", got, want, out)
	}
	for _, w := range []string{
		"the proofs trust these contracts (//lean:trusted): [Axioms.F.trusted]",
		"Axioms.G.spec has no proof Axioms.G.correct",
		"checked 2 contracts, 1 without a proof",
	} {
		if !strings.Contains(out, w) {
			t.Errorf("no %q in:\n%s", w, out)
		}
	}
}
