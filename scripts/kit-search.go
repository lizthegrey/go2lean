//go:build ignore

// Kit-search searches all the states of the HTTP server of Kit
// (https://github.com/kitproj/kit), the function StartServer, at a pinned commit.
//
// It is a complete search for one driver (corpus/kit/driver.go.txt), and not a Lean
// theorem: the Lean kernel does not check it. corpus/kit/README.md says what it
// covers. The search has no limit on the depth and takes no samples: a program with
// more states than maxStates is an error.
//
// For each variant of the code (see variants) it translates the package, runs
// the search in Lean, and compares the line of results with
// corpus/kit/expected.txt. A difference, also in a number of states, is an error:
// find out why before you change the file.
//
//	go run ./scripts/kit-search.go [-jobs n] [-src dir] [variant...]
//
// Build the library first (cd lean && lake build); make kit-search does. It also sets
// GOTOOLCHAIN: this needs the Go version of Kit, or a newer one. It needs
// six to fifteen minutes for all variants with -jobs 3, and about 2 GB for each job.
package main

import (
	"bytes"
	"flag"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"

	"github.com/kitproj/go2lean/internal/translate"
)

const (
	repo      = "https://github.com/kitproj/kit"
	commit    = "97fa6a41484af543c762c531be68156dc3b63a9c"
	maxStates = 1000000
)

// An edit replaces a text that a file of the package has once.
type edit struct{ file, old, new string }

var (
	// Kit calls wg.Add(1) in StartServer, which runs in a goroutine of its own, so
	// wg.Wait of the caller can come first.
	addBeforeGo = []edit{
		{"server.go", "\twg.Add(1)\n", ""},
		{"driver.go", "\tgo StartServer(", "\twg.Add(1)\n\tgo StartServer("},
	}
	// Kit panics if it cannot listen.
	noPanic = []edit{{"server.go", "panic(err)", "log.Println(err)"}}
)

// variants are the programs to search: the code of Kit as it is, and the code with
// its two known findings out of the way. The last two have a data race put in, to
// show that the search finds one.
var variants = []struct {
	name  string
	edits []edit
}{
	{"asis", nil},
	{"add", addBeforeGo},
	{"quiet", slices.Concat(addBeforeGo, noPanic)},
	{"nolock", slices.Concat(addBeforeGo, noPanic, []edit{
		{"driver.go", `node.setStatus("running", "")`, `node.Phase = "running"`},
	})},
	{"nomarshal", slices.Concat(addBeforeGo, noPanic, []edit{
		{"task_node.go", ") MarshalJSON() (", ") marshalJSON() ("},
	})},
}

const system = "startServerSystem"

// search is the Lean code after the model.
const search = `
open Conc

#eval show IO Unit from do
  let sys := internal.` + system + `.system
  let (states, edges) := graph sys %[1]d
  let (raceStates, raceEdges) := graph sys %[1]d (raceSuccessors sys)
  if edges.isNone || raceEdges.isNone then throw (IO.userError "more than %[1]d states")
  IO.println s!"RESULT {states.size} states, {raceStates.size} race states, data race {raceStates.any (cellRaced sys)}, WaitGroup misuse {raceStates.any (wgRaced sys)}, deadlock {states.any (deadlocked sys)}, panic {states.any (·.panicked)}, ends {states.any (mainDone sys)}, forever {(edges.map cyclic).getD true}"
`

func run(dir, name string, args ...string) error {
	cmd := exec.Command(name, args...)
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("%s %s: %v\n%s", name, strings.Join(args, " "), err, out)
	}
	return nil
}

// fetch gives a checkout of Kit at the pinned commit.
func fetch(dir string) error {
	if err := run("", "git", "init", "-q", dir); err != nil {
		return err
	}
	if err := run(dir, "git", "fetch", "-q", "--depth", "1", repo, commit); err != nil {
		return err
	}
	return run(dir, "git", "checkout", "-q", "--detach", "FETCH_HEAD")
}

// pkgFiles are the files of package internal that StartServer needs. The rest of the
// package (the runner of the tasks) does not translate yet.
var pkgFiles = []string{"server.go", "dag.go", "task_node.go", "index.html"}

// module writes the module with the package to translate, and gives the directory of
// the package.
func module(src, dir, root string, edits []edit) (string, error) {
	pkg := filepath.Join(dir, "internal")
	files := map[string]string{}
	for _, f := range []string{"go.mod", "go.sum"} {
		files[filepath.Join(src, f)] = filepath.Join(dir, f)
	}
	for _, f := range pkgFiles {
		files[filepath.Join(src, "internal", f)] = filepath.Join(pkg, f)
	}
	files[filepath.Join(root, "corpus", "kit", "driver.go.txt")] = filepath.Join(pkg, "driver.go")
	// The packages that these files import.
	for _, sub := range []string{"types", "verified"} {
		top := filepath.Join(src, "internal", sub)
		err := filepath.WalkDir(top, func(p string, d fs.DirEntry, err error) error {
			if err != nil || d.IsDir() || !strings.HasSuffix(p, ".go") || strings.HasSuffix(p, "_test.go") {
				return err
			}
			rel, err := filepath.Rel(src, p)
			files[p] = filepath.Join(dir, rel)
			return err
		})
		if err != nil {
			return "", err
		}
	}
	for from, to := range files {
		b, err := os.ReadFile(from)
		if err != nil {
			return "", err
		}
		for _, e := range edits {
			if to != filepath.Join(pkg, e.file) {
				continue
			}
			if n := strings.Count(string(b), e.old); n != 1 {
				return "", fmt.Errorf("%s has %q %d times, want 1", e.file, e.old, n)
			}
			b = []byte(strings.Replace(string(b), e.old, e.new, 1))
		}
		if err := os.MkdirAll(filepath.Dir(to), 0o755); err != nil {
			return "", err
		}
		if err := os.WriteFile(to, b, 0o644); err != nil {
			return "", err
		}
	}
	return pkg, nil
}

// searchOne gives the line of results of one variant.
func searchOne(src, work, root, name string, edits []edit) (string, error) {
	pkg, err := module(src, filepath.Join(work, name), root, edits)
	if err != nil {
		return "", err
	}
	res, err := translate.Dir(pkg, translate.Options{})
	if err != nil {
		return "", err
	}
	if !slices.Equal(res.Systems, []string{system}) {
		return "", fmt.Errorf("the systems are %v, want %s", res.Systems, system)
	}
	// Only the state machine: the other models need the models of the packages
	// that this one imports.
	start := strings.Index(res.Gen, "def "+system+".system")
	end := strings.LastIndex(res.Gen, "\nend "+res.Namespace)
	if start < 0 || end < start || res.Namespace != "internal" {
		return "", fmt.Errorf("the model has no %s.system in the namespace internal", system)
	}
	file := filepath.Join(work, name+".lean")
	text := "import Go2Lean\nopen Go2Lean\n\nnamespace internal\n\n" + res.Gen[start:end] + "\nend internal\n" + fmt.Sprintf(search, maxStates)
	if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
		return "", err
	}
	cmd := exec.Command("lake", "env", "lean", file)
	cmd.Dir = filepath.Join(root, "lean")
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	if err := cmd.Run(); err != nil {
		return "", fmt.Errorf("lean: %v\n%s", err, out.String())
	}
	for line := range strings.Lines(out.String()) {
		if r, ok := strings.CutPrefix(strings.TrimSpace(line), "RESULT "); ok {
			return r, nil
		}
	}
	return "", fmt.Errorf("no result:\n%s", out.String())
}

// readExpected gives the line of each variant in corpus/kit/expected.txt.
func readExpected(root string) (map[string]string, error) {
	b, err := os.ReadFile(filepath.Join(root, "corpus", "kit", "expected.txt"))
	if err != nil {
		return nil, err
	}
	want := map[string]string{}
	for line := range strings.Lines(string(b)) {
		line = strings.TrimSpace(line)
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		name, r, _ := strings.Cut(line, ": ")
		want[name] = r
	}
	return want, nil
}

func mainErr() error {
	jobs := flag.Int("jobs", 1, "the number of searches at the same time")
	src := flag.String("src", "", "a checkout of Kit at the pinned commit (default: fetch it)")
	flag.Parse()
	root, err := os.Getwd()
	if err != nil {
		return err
	}
	want, err := readExpected(root)
	if err != nil {
		return err
	}
	if len(want) != len(variants) {
		return fmt.Errorf("corpus/kit/expected.txt has %d variants, want %d", len(want), len(variants))
	}
	for _, name := range flag.Args() {
		if _, ok := want[name]; !ok {
			return fmt.Errorf("no variant %s", name)
		}
	}
	work, err := os.MkdirTemp("", "kit-search")
	if err != nil {
		return err
	}
	defer os.RemoveAll(work)
	if *src == "" {
		*src = filepath.Join(work, "kit")
		if err := fetch(*src); err != nil {
			return err
		}
	}
	fmt.Printf("the driver corpus/kit/driver.go.txt with StartServer of %s at %s\n", repo, commit)
	var wg sync.WaitGroup
	var mu sync.Mutex
	failed := 0
	slots := make(chan bool, max(1, *jobs))
	for _, v := range variants {
		if flag.NArg() > 0 && !slices.Contains(flag.Args(), v.name) {
			continue
		}
		wg.Add(1)
		go func() {
			defer wg.Done()
			slots <- true
			defer func() { <-slots }()
			got, err := searchOne(*src, work, root, v.name, v.edits)
			mu.Lock()
			defer mu.Unlock()
			switch {
			case err != nil:
				failed++
				fmt.Printf("%s: FAIL: %v\n", v.name, err)
			case got != want[v.name]:
				failed++
				fmt.Printf("%s: FAIL: the result changed\n  got:  %s\n  want: %s\n", v.name, got, want[v.name])
			default:
				fmt.Printf("%s: ok: %s\n", v.name, got)
			}
		}()
	}
	wg.Wait()
	if failed > 0 {
		return fmt.Errorf("%d of the searches failed", failed)
	}
	return nil
}

func main() {
	if err := mainErr(); err != nil {
		fmt.Fprintln(os.Stderr, "kit-search:", err)
		os.Exit(1)
	}
}
