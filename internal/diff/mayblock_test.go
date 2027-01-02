package diff

import (
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The model of a loop with no measure stops at its bound (//lean:may_block,
// issue #1140). Go does not run such a call, so it is unknown, and the calls
// that end agree.
func TestMayBlock(t *testing.T) {
	t.Parallel()
	const cases = 20
	r, err := Run(filepath.Join("testdata", "mayblock"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Skipped)+len(r.Mismatches) != 0 || r.Calls != 4*cases {
		t.Fatalf("unexpected results: %+v", r)
	}
	unknown := map[string]int{}
	for _, u := range r.Unknown {
		name, _, _ := strings.Cut(u.Call, "(")
		unknown[name]++
		if u.Lean != "blocked" || u.Go != "not run" || !slices.Equal(u.Placeholders, []string{"loopBound"}) {
			t.Errorf("unexpected unknown: %+v", u)
		}
	}
	for _, name := range []string{"Down", "Calls", "Steps"} {
		if n := unknown[name]; n == 0 || n == cases {
			t.Errorf("%d calls of %s are unknown, want some of the %d", n, name, cases)
		}
	}
}

// Go hangs where the model returns: a difference, for the first two calls of
// the function in run-diff. The others do not run, since each one takes 20
// seconds. For mutate (GoResults) each call runs, for a second.
func TestMayBlockHang(t *testing.T) {
	t.Parallel()
	src := "package p\n\n//lean:may_block\nfunc F(n int) int {\n\tfor n != n {\n\t}\n\treturn 0\n}\n"
	dir := t.TempDir()
	for name, text := range map[string]string{"go.mod": "module p\n\ngo 1.24\n", "p.go": src} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	opts := Options{Cases: 4, Seed: 1}
	replace := map[string][]byte{filepath.Join(dir, "p.go"): []byte(strings.Replace(src, "n != n", "n == n", 1))}
	got, err := GoResults(dir, res, "F", opts, replace)
	if err != nil {
		t.Fatal(err)
	}
	if want := []string{"hang", "hang", "hang", "hang"}; !slices.Equal(got, want) {
		t.Errorf("results %q, want %q", got, want)
	}
	testPkgMu.Lock()
	all, _, _ := makeCalls(res, opts, "F")
	goSrc := goTestSource(res, all, nil)
	testPkgMu.Unlock()
	out, err := runGo(dir, goSrc, replace)
	if err != nil {
		t.Fatal(err)
	}
	if want := map[int]string{0: "hang", 1: "hang", 2: notRun, 3: notRun}; !maps.Equal(out, want) {
		t.Errorf("results %q, want %q", out, want)
	}
	calls := make([]call, 2)
	for i := range calls {
		calls[i].fn = res.Funcs[0]
	}
	r := &Report{}
	r.compare(needLean(t), res, nil, calls, map[int]string{0: "hang", 1: notRun}, map[int]string{0: "0", 1: "0"}, nil, make([][]string, 2), make([][]string, 2))
	if len(r.Mismatches) != 1 || r.Mismatches[0].Go != "hang" || len(r.Unknown) != 1 {
		t.Errorf("a hang where the model returns: %+v", r)
	}
}

// The default proofs of the contracts that are true build, and those of the
// contracts that are false fail: a function that can return does not have the
// contract false, whatever the bound of its loop is, and a panic is not a
// block (issue #1140).
func TestMayBlockProof(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", "mayblockproof"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	proofs := strings.Replace(translate.ProofFile(res, ""), "import "+res.GenModule+"\n", "", 1)
	src := res.Gen + "\nset_option experimental.vcgen true\n" + proofs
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
				name, _, _ = strings.Cut(rest, ".")
			}
		}
		failed[name] = true
	}
	var want []string
	for _, fn := range res.Funcs {
		if strings.HasPrefix(fn.Name, "Bad") {
			want = append(want, fn.Name)
		}
	}
	slices.Sort(want)
	if got := slices.Sorted(maps.Keys(failed)); len(want) != 9 || !slices.Equal(got, want) {
		t.Errorf("the proofs of %v fail, want %v\n%s", got, want, out)
	}
}

// The compiled model knows the value of the bound, and a proof does not: a
// proof with it needs an axiom that the axiom check rejects.
func TestMayBlockBound(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	for _, tactic := range []string{"rfl", "decide", "simp [Go2Lean.loopBound]", "unfold Go2Lean.loopBound; rfl"} {
		if out, err := runLeanFile(lean, "import Go2Lean\nexample : Go2Lean.loopBound = 10000 := by "+tactic+"\n", false); err == nil {
			t.Errorf("%s proves the value of the bound\n%s", tactic, out)
		}
	}
	out, err := runLeanFile(lean, "import Go2Lean\ntheorem t : Go2Lean.loopBound = 10000 := by native_decide\n#print axioms t\n", false)
	if err != nil || !strings.Contains(out, "native_decide") {
		t.Errorf("native_decide: %v\n%s", err, out)
	}
}
