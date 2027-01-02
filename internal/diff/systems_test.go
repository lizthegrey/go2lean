package diff

import (
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestSystems runs the concurrent programs of the examples and of
// internal/explore in Go: each outcome of a run must be one that the model
// has. The end of the name of a program says what Go does, and a run must
// show it. Some outcomes are rare: if one does not show, the program runs
// again, with more runs, before the test fails (issue #1214).
func TestSystems(t *testing.T) {
	lean := needLean(t)
	var dirs []string
	for _, root := range []string{filepath.Join("..", "explore", "testdata"), filepath.Join("..", "..", "examples")} {
		entries, err := os.ReadDir(root)
		if err != nil {
			t.Fatal(err)
		}
		for _, e := range entries {
			dir := filepath.Join(root, e.Name())
			if goFilesHave(t, dir, "\n//lean:system\n") {
				dirs = append(dirs, dir)
			}
		}
	}
	if len(dirs) < 20 {
		t.Fatalf("%d packages with concurrent programs, want 20 or more: %v", len(dirs), dirs)
	}
	for _, dir := range dirs {
		t.Run(filepath.Base(dir), func(t *testing.T) {
			res, err := translate.Dir(dir, translate.Options{})
			if err != nil {
				t.Fatal(err)
			}
			models, err := systemModels(res, lean)
			if err != nil {
				t.Fatal(err)
			}
			all := res.SystemRuns
			for _, runs := range []int{120, 1000, 1000, 1000} {
				reps, err := compareSystems(dir, res, models, runs)
				if err != nil {
					t.Fatal(err)
				}
				if len(reps) != len(res.SystemRuns) {
					t.Fatalf("%d reports for %d systems", len(reps), len(res.SystemRuns))
				}
				missing := map[string]string{}
				for _, r := range reps {
					// Also in a run for a rare outcome: more runs must
					// not hide a difference.
					checkSystem(t, r)
					if want := missingOutcome(r); want != "" {
						missing[r.Name] = want
						t.Logf("%s: no run of %d in Go has the outcome %s: %v", r.Name, r.Runs, want, r.Seen)
					}
				}
				res.SystemRuns = slices.DeleteFunc(slices.Clone(all), func(s translate.SystemRun) bool { return missing[s.Name] == "" })
				if len(missing) == 0 || t.Failed() {
					break
				}
			}
			if !t.Failed() {
				for _, s := range res.SystemRuns {
					t.Errorf("%s: no run in Go has the outcome that its name says", s.Name)
				}
			}
		})
	}
}

// checkSystem checks what is true for each report of a program of TestSystems,
// however many runs it has.
func checkSystem(t *testing.T, r SystemReport) {
	t.Helper()
	if strings.HasSuffix(r.Name, "Race") && r.Undefined == "" || strings.HasSuffix(r.Name, "OK") && r.Undefined != "" {
		t.Errorf("%s: undefined: %q", r.Name, r.Undefined)
	}
	// These programs end, or panic. A process that is slow to
	// exit is not a hang, also if another goroutine runs forever.
	if (strings.HasSuffix(r.Name, "Race") || strings.HasSuffix(r.Name, "OK")) && slices.Contains(r.Seen, sysHang) {
		t.Errorf("%s: a hang in Go: %v", r.Name, r.Seen)
	}
	if r.Skipped != "" || r.NoRace != "" {
		t.Errorf("%s: not compared: %s%s", r.Name, r.Skipped, r.NoRace)
	}
	for _, m := range r.Mismatches {
		t.Errorf("%s: the model does not have an outcome of Go: %s\nmodel: %s", r.Name, m.Go, m.Lean)
	}
}

// missingOutcome gives the outcome that the name of the program says and that
// no run had, or "".
func missingOutcome(r SystemReport) string {
	// Go accepts an Add(0) next to a Wait that does not wait.
	if r.Name == "AddZeroRace" {
		return ""
	}
	for suffix, want := range map[string]string{"OK": sysEnd, "Unknown": sysEnd, "Panic": sysPanic, "Deadlock": sysDeadlock, "Race": sysRace} {
		if strings.HasSuffix(r.Name, suffix) && !slices.Contains(r.Seen, want) {
			return want
		}
	}
	return ""
}

// TestSystemsHiddenRace tests which programs have a race that a default case
// hides in the model of run-diff (issue #941): one that is there only if the
// model goes past a panic of the program itself is none.
func TestSystemsHiddenRace(t *testing.T) {
	res, err := translate.Dir(filepath.Join("..", "explore", "testdata", "hiddenrace"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	models, err := systemModels(res, needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	for name, want := range map[string]string{"MisusePanic": "panic", "RoomPanic": "panic race", "UnlockRace": "race", "BothRace": "waitgroup", "BothOK": ""} {
		var got []string
		for _, outcome := range []string{sysPanic, sysRace, sysWGRace} {
			if models[name].has[outcome] {
				got = append(got, outcome)
			}
		}
		if strings.Join(got, " ") != want {
			t.Errorf("%s: the model has %v, want %q", name, got, want)
		}
	}
}

// TestSystemsSites tests that a run makes the statements of its own system
// slow: a race that needs two slow statements is hard to find with those of the
// whole package.
func TestSystemsSites(t *testing.T) {
	dir := filepath.Join("..", "explore", "testdata", "waitgroup")
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	tmp := t.TempDir()
	if err := buildSystems(dir, res, tmp, filepath.Join(tmp, "x.test"), false); err != nil {
		t.Fatal(err)
	}
	files, err := filepath.Glob(filepath.Join(tmp, "x.test*.go"))
	if err != nil {
		t.Fatal(err)
	}
	var text string
	for _, f := range files {
		b, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		text += string(b)
	}
	_, list, ok := strings.Cut(text, "var go2leanSites = [][]int{")
	if !ok {
		t.Fatal("no go2leanSites")
	}
	list, _, _ = strings.Cut(list, "\n")
	sites := strings.Split(list, "[]int{")[1:]
	if len(sites) != len(res.SystemRuns) {
		t.Fatalf("%d lists for %d systems", len(sites), len(res.SystemRuns))
	}
	// The statements of the function, or of the function and of a method.
	want := map[string][]string{
		"AddInGoroutineRace": {"var wg sync.WaitGroup", "go func()", "wg.Add(1)", "wg.Done()", "wg.Wait()"},
		"FieldRace":          {"s := server{}", "go s.start()", "s.wg.Wait()", "s.wg.Add(1)", "s.n++", "s.wg.Done()"},
	}
	for i, sys := range res.SystemRuns {
		stmts, ok := want[sys.Name]
		if !ok {
			continue
		}
		ids := strings.Split(strings.TrimRight(sites[i], "}, "), ", ")
		if len(ids) != len(stmts) {
			t.Errorf("%s: the statements %v, want %d", sys.Name, ids, len(stmts))
		}
		for _, id := range ids {
			_, at, _ := strings.Cut(text, "go2leanYield("+id+"); ")
			if !slices.ContainsFunc(stmts, func(s string) bool { return strings.HasPrefix(at, s) }) {
				t.Errorf("%s: the statement %.30q of another function", sys.Name, at)
			}
		}
	}
}

// TestSystemsFindWrongModels changes a model, and the test must find it: each
// case takes one outcome away from the model of a program that has it in Go.
func TestSystemsFindWrongModels(t *testing.T) {
	lean := needLean(t)
	for _, c := range []struct {
		dir, system string
		change      func(m *sysModel)
		want        string // the start of the report of Go
	}{
		// The model before #937 had no race of an Add with a Wait.
		{"waitgroup", "ReuseRace", func(m *sysModel) { delete(m.has, sysWGRace) }, "panic|race"},
		{"waitgroup", "NegativePanic", func(m *sysModel) { delete(m.has, sysPanic) }, "panic"},
		{"defers", "DoneDeadlock", func(m *sysModel) { delete(m.has, sysDeadlock) }, "deadlock"},
		{"assigns", "BlankReadRace", func(m *sysModel) { delete(m.has, sysRace) }, "race"},
		{"assigns", "WrapOK", func(m *sysModel) { delete(m.has, sysEnd) }, "end"},
		{"ends", "Ptrs", func(m *sysModel) { m.ends = m.ends[:0] }, "an end with x = 5, y = 11"},
		{"ends", "Mix", func(m *sysModel) {
			for i := range m.ends {
				m.ends[i].cells = make([]string, len(m.ends[i].cells))
			}
		}, "an end with "},
		{"ends", "Calls", func(m *sysModel) {
			for i := range m.ends {
				m.ends[i].locals = make([]string, len(m.ends[i].locals))
			}
		}, "an end with a = "},
		// Go has the lost update in some runs only.
		{"ends", "Upd", func(m *sysModel) {
			m.ends = slices.DeleteFunc(m.ends, func(e sysModelEnd) bool { return !slices.Contains(e.cells, "3") })
		}, "an end with "},
	} {
		t.Run(c.system, func(t *testing.T) {
			dir := filepath.Join("..", "explore", "testdata", c.dir)
			res, err := translate.Dir(dir, translate.Options{})
			if err != nil {
				t.Fatal(err)
			}
			res.SystemRuns = slices.DeleteFunc(res.SystemRuns, func(s translate.SystemRun) bool { return s.Name != c.system })
			models, err := systemModels(res, lean)
			if err != nil {
				t.Fatal(err)
			}
			m := models[c.system]
			c.change(&m)
			models[c.system] = m
			reps, err := compareSystems(dir, res, models, 400)
			if err != nil {
				t.Fatal(err)
			}
			rep := &Report{Systems: reps}
			if !rep.SystemsDiffer() {
				t.Fatalf("no mismatch: %+v", reps)
			}
			got := reps[0].Mismatches[0].Go
			if !slices.ContainsFunc(strings.Split(c.want, "|"), func(w string) bool { return strings.HasPrefix(got, w) }) {
				t.Errorf("the mismatch is %q, want %q", got, c.want)
			}
		})
	}
}

// TestSystemsProcess tests the ends of a process that no Go program of the tests
// has: one that hangs with a model that always ends, and one that stops in a
// run with no error.
func TestSystemsProcess(t *testing.T) {
	if _, err := exec.LookPath("sh"); err != nil {
		t.Skip(err)
	}
	dir := t.TempDir()
	run := func(script string, has ...string) (*sysCompare, int, error) {
		bin := filepath.Join(dir, "x.test")
		if err := os.WriteFile(bin, []byte("#!/bin/sh\n"+script+"\n"), 0o755); err != nil {
			t.Fatal(err)
		}
		c := &sysCompare{sys: translate.SystemRun{Name: "Prog"}, model: sysModel{has: map[string]bool{}},
			rep: &SystemReport{}, seen: map[string]bool{}, told: map[string]bool{}}
		for _, o := range has {
			c.model.has[o] = true
		}
		n, err := c.process(bin, dir, 2, 1, time.Second, time.Minute)
		return c, n, err
	}
	hang := "echo RUN; echo OK; echo RUN; exec sleep 60"
	c, n, err := run(hang, sysEnd)
	if err != nil || n != 2 || c.hangs != 1 || len(c.rep.Mismatches) != 1 || !strings.HasPrefix(c.rep.Mismatches[0].Go, "hang\n") {
		t.Errorf("a hang: %d runs, %d hangs, %+v, %v", n, c.hangs, c.rep.Mismatches, err)
	}
	c, n, err = run(hang, sysEnd, sysDeadlock)
	if err != nil || n != 2 || c.hangs != 1 || len(c.rep.Mismatches) != 0 || !c.seen[sysHang] {
		t.Errorf("a hang that the model has: %d runs, %d hangs, %+v, %v", n, c.hangs, c.rep.Mismatches, err)
	}
	if _, n, err = run("echo RUN; echo OK; echo RUN; echo OK", sysEnd); err != nil || n != 2 {
		t.Errorf("two runs: %d, %v", n, err)
	}
	for _, script := range []string{"exit 0", "echo RUN", "echo RUN; echo OK; echo RUN"} {
		if _, _, err = run(script, sysEnd); err == nil || !strings.Contains(err.Error(), "the system Prog did not run") {
			t.Errorf("%s: %v", script, err)
		}
	}
}

// TestSystemsHang: a run that neither ends nor gives an error is an outcome.
// The race detector turns off Go's check for a deadlock, and a model with no
// deadlock and no cycle excludes a hang.
func TestSystemsHang(t *testing.T) {
	m := sysModel{has: map[string]bool{sysEnd: true}}
	if !m.excludes(sysHang) || !m.excludes(sysDeadlock) || m.excludes(sysEnd) {
		t.Error("a model that always ends")
	}
	for _, o := range []string{sysDeadlock, sysForever} {
		if (sysModel{has: map[string]bool{o: true}}).excludes(sysHang) {
			t.Errorf("a model with %s permits a hang", o)
		}
	}
	for _, o := range []string{sysRace, sysWGRace} {
		if (sysModel{has: map[string]bool{o: true}}).excludes(sysPanic) {
			t.Errorf("a model with %s has no defined behaviour", o)
		}
	}
}

func TestCrash(t *testing.T) {
	for text, want := range map[string]string{
		"==================\nWARNING: DATA RACE\nRead at":                         sysRace,
		"fatal error: concurrent map writes\n":                                    sysRace,
		"fatal error: all goroutines are asleep - deadlock!\n\ngoroutine 1":       sysDeadlock,
		"fatal error: sync: unlock of unlocked mutex\n":                           sysPanic,
		"--- FAIL: TestGo2LeanSystem (0.00s)\npanic: send on closed channel [rec": sysPanic,
		"panic: sync: negative WaitGroup counter\n":                               sysPanic,
		"runtime: out of memory\nfatal error: out of memory":                      "",
	} {
		if got := crash(text); got != want {
			t.Errorf("crash(%q) = %q, want %q", text, got, want)
		}
	}
}

func goFilesHave(t *testing.T, dir, text string) bool {
	t.Helper()
	files, err := filepath.Glob(filepath.Join(dir, "*.go"))
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range files {
		src, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		if strings.Contains(string(src), text) {
			return true
		}
	}
	return false
}

// TestSystemsTestMain: a TestMain that ends the process with no error before
// the system runs is an error, and not a program with no difference.
func TestSystemsTestMain(t *testing.T) {
	lean := needLean(t)
	dir := filepath.Join("testdata", "testmain")
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	reps, err := runSystems(dir, res, Options{LeanDir: lean, Runs: 10})
	if err == nil || !strings.Contains(err.Error(), "the system Prog did not run") {
		t.Errorf("%+v, %v", reps, err)
	}
	t.Setenv("GO2LEAN_TEST_INTEGRATION", "1")
	reps, err = runSystems(dir, res, Options{LeanDir: lean, Runs: 10})
	if err != nil || len(reps) != 1 || reps[0].Runs == 0 || len(reps[0].Mismatches) > 0 {
		t.Errorf("with m.Run: %+v, %v", reps, err)
	}
}

// TestSystemsPrint: the report does not say "0 different" if nothing was
// compared.
func TestSystemsPrint(t *testing.T) {
	for _, c := range []struct {
		rep  SystemReport
		want string
	}{
		{SystemReport{Name: "A", Runs: 4, Race: 2, States: 9, Seen: []string{"end"}}, "against 9 states of the model: 0 different"},
		{SystemReport{Name: "A", Runs: 4, Race: 2, States: 9, Seen: []string{"race"}, Undefined: "the model has a data race"}, "not compared: the model has a data race (4 runs"},
		{SystemReport{Name: "A", Skipped: "too many"}, "not compared: too many"},
	} {
		var b strings.Builder
		c.rep.print(&b, ".")
		if got := b.String(); !strings.Contains(got, c.want) || strings.Contains(got, "different") != strings.Contains(c.want, "different") {
			t.Errorf("%q has no %q", got, c.want)
		}
	}
}

// TestSystemsOldGo: the runner works in a module with go 1.17, and a program
// with a long loop is not a hang.
func TestSystemsOldGo(t *testing.T) {
	lean := needLean(t)
	dir := filepath.Join("testdata", "oldgo")
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	reps, err := runSystems(dir, res, Options{LeanDir: lean, Runs: 10})
	if err != nil {
		t.Fatal(err)
	}
	if len(reps) != 2 {
		t.Fatalf("%d systems, want 2", len(reps))
	}
	for _, r := range reps {
		if len(r.Mismatches) > 0 || r.Runs == 0 || !slices.Equal(r.Seen, []string{sysEnd}) {
			t.Errorf("%+v", r)
		}
	}
	if reps, err := runSystems(dir, res, Options{LeanDir: lean, Runs: -1}); err != nil || reps != nil {
		t.Errorf("no runs: %+v, %v", reps, err)
	}
}

func TestStructLiteralArguments(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "literalarg"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 3 {
		t.Fatalf("got %d systems, want 3", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

// TestMapPointers: a map of pointers to structs (#928).
func TestMapPointers(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "mapptr"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 33 {
		t.Fatalf("got %d systems, want 33", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

// TestChannelPointers: a channel of pointers to structs (#928).
func TestChannelPointers(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "chanptr"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 24 {
		t.Fatalf("got %d systems, want 24", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

// TestGoParams: a parameter that a function literal uses, of a function that the
// program only starts with go (#928).
func TestGoParams(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "goparam"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 12 {
		t.Fatalf("got %d systems, want 12", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

// TestLogger: a *log.Logger of a concurrent program, also a nil one (#928).
func TestLogger(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "logger"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 12 {
		t.Fatalf("got %d systems, want 12", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

// TestTimers: time.Sleep, a receive from time.After, and time.AfterFunc (#710).
func TestTimers(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "timers"), Options{LeanDir: needLean(t), Runs: 40})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 33 {
		t.Fatalf("got %d systems, want 33", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

// TestOtherPackage compares programs that call the functions of another package of the
// module with Go (#928).
func TestOtherPackage(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "otherpkg"), Options{LeanDir: needLean(t), Runs: 60})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 13 {
		t.Fatalf("got %d systems, want 13", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

// TestValueReceiver compares programs that call methods with a value receiver with Go
// (#928).
func TestValueReceiver(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "valuerecv"), Options{LeanDir: needLean(t), Runs: 60})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 11 {
		t.Fatalf("got %d systems, want 11", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

// TestFileStat compares programs that call os.Stat with Go (#928).
func TestFileStat(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "filestat"), Options{LeanDir: needLean(t), Runs: 40})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 8 {
		t.Fatalf("got %d systems, want 8", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
	}
}

// TestLifted: the calls of the test are at the right places in a file that go2lean gives
// a new text (#1963).
func TestLifted(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "lifted"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 4 {
		t.Fatalf("got %d systems, want 4", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

// TestAliasPointer: an alias of a pointer type is the pointer type (#1552).
func TestAliasPointer(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "aliasptr"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 6 {
		t.Fatalf("got %d systems, want 6", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

// TestMapPointersRange: a nil pointer from a range, with no m[k] (#928).
func TestMapPointersRange(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "mapptrrange"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 1 {
		t.Fatalf("got %d systems, want 1", len(rep.Systems))
	}
	checkSystem(t, rep.Systems[0])
	if want := missingOutcome(rep.Systems[0]); want != "" {
		t.Errorf("missing %s in %v", want, rep.Systems[0].Seen)
	}
}

// TestSharedEntry checks element reads after the first iteration (#1474).
func TestSharedEntry(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "sharedentry"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 8 {
		t.Fatalf("got %d systems, want 8", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

// TestNamedClosure checks direct calls of a local closure (#1474).
func TestNamedClosure(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "namedclosure"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 5 {
		t.Fatalf("got %d systems, want 5", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

func TestStringKeysWithErrors(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "keyerror"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 5 {
		t.Fatalf("got %d systems, want 5", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

func TestDeferredText(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "defertext"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 2 {
		t.Fatalf("got %d systems, want 2", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

func TestSliceNil(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "sysslicenil"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 5 {
		t.Fatalf("got %d systems, want 5", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

func TestSharedField(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "sharedfield"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 4 {
		t.Fatalf("got %d systems, want 4", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}

func TestSharedKeys(t *testing.T) {
	rep, err := Run(filepath.Join("testdata", "sharedkeys"), Options{LeanDir: needLean(t), Runs: 20})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Systems) != 4 {
		t.Fatalf("got %d systems, want 4", len(rep.Systems))
	}
	for _, r := range rep.Systems {
		checkSystem(t, r)
		if want := missingOutcome(r); want != "" {
			t.Errorf("%s: missing %s in %v", r.Name, want, r.Seen)
		}
	}
}
