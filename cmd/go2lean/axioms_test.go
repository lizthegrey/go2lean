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

// TestCheckAxioms runs the axiom check on testdata/axioms/Axioms.lean. The
// check walks what many theorems use one time only, so the file has theorems
// that a wrong way to share the walk does not report.
func TestCheckAxioms(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	src, err := filepath.Abs("testdata/axioms/Axioms.lean")
	if err != nil {
		t.Fatal(err)
	}
	script, err := filepath.Abs("assets/CheckAxioms.lean")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	lean := func(args ...string) (string, error) {
		cmd := exec.Command("lean", args...)
		cmd.Dir = "../../lean" // It has the lean-toolchain file.
		cmd.Env = append(os.Environ(), "LEAN_PATH="+dir)
		out, err := cmd.CombinedOutput()
		return string(out), err
	}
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
