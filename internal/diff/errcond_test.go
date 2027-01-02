package diff

import (
	"maps"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The condition of an Error method is an obligation of the proof of each
// function that makes an error of the type, also with //lean:may_panic and
// recover (issue #1630): the proof of each function Bad… fails, and no other.
func TestErrCondProof(t *testing.T) {
	t.Parallel()
	badProofs(t, "errcondproof", 8)
}

// badProofs checks the package testdata/dir: the proof of each of its n functions
// Bad… fails, and no other. deps are the packages of testdata that it imports.
func badProofs(t *testing.T, dir string, n int, deps ...string) {
	t.Helper()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", dir), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	var want []string
	for _, f := range res.Funcs {
		if strings.HasPrefix(f.Name, "Bad") && f.Lifted == "" {
			want = append(want, f.Name)
		}
	}
	if len(want) != n {
		t.Fatalf("the functions with no proof are %v, want %d", want, n)
	}
	slices.Sort(want)
	proofs := strings.Replace(translate.ProofFile(res, ""), "import "+res.GenModule+"\n", "", 1)
	gens := ""
	for _, d := range deps {
		dep, err := translate.Dir(filepath.Join("testdata", d), translate.Options{})
		if err != nil {
			t.Fatal(err)
		}
		gens += dep.Gen + "\n"
	}
	src := gens + res.Gen + "\nset_option experimental.vcgen true\n" + proofs
	if len(deps) > 0 {
		// One file has all the models, and Lean permits an import only at its start.
		src = "import Go2Lean\n" + regexp.MustCompile(`(?m)^import .*\n`).ReplaceAllString(src, "")
	}
	out, err := runLeanFile(lean, src, false)
	if err == nil {
		t.Fatal("each proof builds")
	}
	lines := strings.Split(src, "\n")
	failed := map[string]bool{}
	for _, m := range regexp.MustCompile(`(?m)^Refute\.lean:(\d+):\d+: error`).FindAllStringSubmatch(out, -1) {
		n, _ := strconv.Atoi(m[1])
		name := ""
		for _, l := range lines[:n] {
			if rest, ok := strings.CutPrefix(l, "theorem "); ok {
				name, _, _ = strings.Cut(rest, ".correct")
			}
		}
		failed[name] = true
	}
	if got := slices.Sorted(maps.Keys(failed)); !slices.Equal(got, want) {
		t.Errorf("the proofs of %v fail, want %v\n%s", got, want, out)
	} // A timeout hides the message of go_verify and the condition.
	if strings.Contains(out, "maximum number of heartbeats") {
		t.Errorf("a proof ends with a timeout:\n%s", out)
	}
}

// The model stops at an error whose Error method can panic, and Go goes on:
// that is unknown, and not a difference.
func TestErrCondUnknown(t *testing.T) {
	t.Parallel()
	r, err := Run(filepath.Join("testdata", "errcondproof"), Options{LeanDir: needLean(t), Cases: 20, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Mismatches)+len(r.Failed) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	unknown := map[string]bool{}
	for _, u := range r.Unknown {
		name, _, _ := strings.Cut(u.Call, "(")
		unknown[name] = true
		if !slices.Equal(u.Placeholders, []string{sliceCapacity}) || u.Go == "panic" {
			t.Errorf("unexpected unknown result: %+v", u)
		}
	}
	for _, f := range []string{"Bad", "BadZero", "BadPanic", "BadRecover"} {
		if !unknown[f] {
			t.Errorf("%s is not unknown: %v", f, unknown)
		}
	}
}
