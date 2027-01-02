package main

import (
	"bytes"
	_ "embed"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"
	"sync"

	"github.com/kitproj/go2lean/internal/libstatus"
	"github.com/kitproj/go2lean/internal/translate"
)

// The layout of issue #110: the Lean files of a package are next to its Go
// files (<dir>/<pkg>_gen.lean and <dir>/<pkg>_proofs.lean), and one Lake
// project at the root of each Go module, next to go.mod, builds them.

// goPackage is a package that go list gives.
type goPackage struct {
	Dir, ImportPath, Name string
	Module                *struct{ Path, Dir string }
	// Deps are the packages that it imports, directly or through others.
	Deps []string
}

func (p *goPackage) names() translate.Names {
	return translate.PackageNames(relPath(p), p.Name)
}

// relPath gives the path of the package from the root of its module, with /.
func relPath(p *goPackage) string {
	rel := strings.TrimPrefix(strings.TrimPrefix(p.ImportPath, p.Module.Path), "/")
	return rel
}

// goList runs go list -json in dir.
func goList(dir string, args ...string) ([]*goPackage, error) {
	cmd := exec.Command("go", append([]string{"list", "-json=Dir,ImportPath,Name,Module,Deps"}, args...)...)
	cmd.Dir = dir
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("go list %s: %v\n%s", strings.Join(args, " "), err, stderr.String())
	}
	var pkgs []*goPackage
	dec := json.NewDecoder(bytes.NewReader(out))
	for dec.More() {
		var p goPackage
		if err := dec.Decode(&p); err != nil {
			return nil, err
		}
		pkgs = append(pkgs, &p)
	}
	return pkgs, nil
}

// goPackages gives the packages of the package directories (see
// packageDirs).
func goPackages(args []string) ([]*goPackage, error) {
	return goPackagesAll(args, false)
}

// goPackagesAll is goPackages. If all is true, a pattern gives the packages
// with no //lean: comment too.
func goPackagesAll(args []string, all bool) ([]*goPackage, error) {
	dirs, err := listPackageDirs(args, all)
	if err != nil {
		return nil, err
	}
	var out []*goPackage
	for _, dir := range dirs {
		pkgs, err := goList(dir, ".")
		if err != nil {
			return nil, err
		}
		p := pkgs[0]
		if p.Module == nil {
			return nil, fmt.Errorf("%s: the package is not in a Go module; go2lean needs one (go mod init)", dir)
		}
		out = append(out, p)
	}
	return out, nil
}

// project is the Lake project of a Go module.
type project struct {
	dir, modPath string
	// pkgs are the packages of the module, by import path.
	pkgs map[string]*goPackage
	// modules gives the package of each Lean module of the module (the
	// generated file and the proof file), by the parts of its name.
	modules map[string]*goPackage
	// roots are the Lean modules to add to the lakefile.
	roots []string
	// done are the packages that gen translated in this run.
	done map[string]bool
	// named are the packages that the command names, not only imports.
	named map[string]bool
}

// errOldLayout is the error for a Lean project in lean/ that go2lean made
// before the Lean files moved next to the Go code (issue #110).
func errOldLayout(dir string) error {
	return fmt.Errorf("%s has a Lean project of an older go2lean, which kept all the Lean files in lean/.\n"+
		"go2lean now puts the Lean files of each package next to its Go files, with one Lake project next to go.mod.\n"+
		"Run go2lean init -migrate in %s: it makes the lakefile.toml, moves each proof file lean/<Root>/Proofs/<Pkg>.lean to\n"+
		"<dir>/<pkg>_proofs.lean and changes its imports and its namespace (it overwrites and removes nothing).\n"+
		"Then run go2lean gen ./... and go2lean check ./..., and remove lean/ (docs/tutorial.md, \"From an older go2lean\")",
		filepath.Join(dir, "lean"), dir)
}

// openProject opens the Lake project of the Go module in dir.
func openProject(dir, modPath string) (*project, error) {
	if _, err := os.Stat(filepath.Join(dir, "lakefile.toml")); err != nil {
		if _, err := os.Stat(filepath.Join(dir, "lean", "lakefile.toml")); err == nil {
			return nil, errOldLayout(dir)
		}
		return nil, fmt.Errorf("%s has no lakefile.toml: run go2lean init there (next to go.mod)", dir)
	}
	all, err := goList(dir, "./...")
	if err != nil {
		return nil, err
	}
	p := &project{dir: dir, modPath: modPath, pkgs: map[string]*goPackage{}, modules: map[string]*goPackage{}}
	for _, pkg := range all {
		p.pkgs[pkg.ImportPath] = pkg
		n := pkg.names()
		p.modules[rawModule(n.GenModule)] = pkg
		p.modules[rawModule(n.ProofModule)] = pkg
	}
	return p, nil
}

// checkNames checks that no other package of the module that has Lean files
// has the namespace of pkg.
func (p *project) checkNames(pkg *goPackage) error {
	ns := pkg.names().Namespace
	var others []string
	for _, o := range p.pkgs {
		if o.ImportPath == pkg.ImportPath || o.names().Namespace != ns {
			continue
		}
		if _, err := os.Stat(filepath.Join(o.Dir, translate.GenFile(o.Name))); err == nil {
			others = append(others, o.ImportPath)
		}
	}
	if len(others) > 0 {
		sort.Strings(others)
		return translate.NameClash(ns, others[0], pkg.ImportPath)
	}
	return nil
}

// gen translates a package of the module, writes its generated file, and
// makes or updates its proof file. Then it does the same for the other
// packages of the module that the model imports, which have not been done
// in this run (issue #146), so that lake can build the model.
func (p *project) gen(pkg *goPackage, stdout io.Writer) error {
	return p.genPkg(pkg, stdout, false)
}

// genTarget is gen of a package that the command names. Its code is all
// reachable if it has no contracts. A package that is only imported is
// translated for what the packages that import it reach (issue #355).
func (p *project) genTarget(pkg *goPackage, stdout io.Writer) error {
	return p.genPkg(pkg, stdout, true)
}

func (p *project) genPkg(pkg *goPackage, stdout io.Writer, target bool) error {
	if p.named == nil {
		p.named = map[string]bool{}
	}
	if target {
		p.named[pkg.ImportPath] = true
	}
	if p.done == nil {
		p.done = map[string]bool{}
	}
	if p.done[pkg.ImportPath] {
		return nil
	}
	p.done[pkg.ImportPath] = true
	res, err := p.genOne(pkg, stdout, !p.named[pkg.ImportPath])
	if err != nil {
		return err
	}
	for _, d := range res.Deps {
		dep, ok := p.pkgs[d.Path]
		if !ok {
			continue
		}
		if err := p.genPkg(dep, stdout, false); err != nil {
			return fmt.Errorf("%s, which %s imports: %w", dep.ImportPath, pkg.ImportPath, err)
		}
	}
	return nil
}

// genOne is gen of one package.
func (p *project) genOne(pkg *goPackage, stdout io.Writer, imported bool) (*translate.Result, error) {
	if err := p.checkNames(pkg); err != nil {
		return nil, err
	}
	res, err := translate.Dir(pkg.Dir, translate.Options{PkgPath: pkg.ImportPath, ModulePath: pkg.Module.Path, Version: buildVersion(), Imported: imported})
	if err != nil {
		return nil, err
	}
	genPath := filepath.Join(pkg.Dir, translate.GenFile(pkg.Name))
	proofPath := filepath.Join(pkg.Dir, translate.ProofFileName(pkg.Name))
	if err := writeFile(genPath, res.Gen); err != nil {
		return nil, err
	}
	old, err := os.ReadFile(proofPath)
	if err != nil && !errors.Is(err, os.ErrNotExist) {
		return nil, err
	}
	proofs := translate.ProofFile(res, string(old))
	if proofs != string(old) {
		if err := writeFile(proofPath, proofs); err != nil {
			return nil, err
		}
	}
	if err := p.checkImports(pkg, proofPath, proofs); err != nil {
		return nil, err
	}
	p.roots = append(p.roots, res.GenModule, res.ProofModule)
	fmt.Fprintf(stdout, "%s → %s\n", displayPath(pkg.Dir), displayPath(genPath))
	for _, fn := range res.Funcs {
		if fn.MayBlock {
			// The contract does not say that the function returns.
			fmt.Fprintf(stdout, "  %s: %s has //lean:may_block: its contract says only \"if %s returns, then …\". The proof does not show that it returns.\n",
				displayPath(fn.Pos.String()), fn.Name, fn.Name)
		}
	}
	for _, f := range res.OmittedFields {
		// The model has the other fields of the struct (issue #1789).
		fmt.Fprintf(stdout, "  note: the model leaves out the field %s. A contract about a value of the struct says nothing about this field, and go2lean refuses the code that can see it (docs/trust.md).\n", f)
	}
	if len(res.ExportedVars) > 0 {
		// Another module can write an exported variable (issue #721).
		fmt.Fprintf(stdout, "  note: this model takes the exported variables %s as constants: no package of this module writes them outside its _test.go files, and the proofs assume that no package of another module does; they do not cover a test binary (docs/trust.md).\n", strings.Join(res.ExportedVars, ", "))
	}
	if note := translate.AssumptionNote(res.Unicode); note != "" {
		// The proof is about the Unicode tables of the target Go, whatever Go
		// is installed (#469, #470).
		fmt.Fprintf(stdout, "  note: this model %s.\n", note)
		if tc := translate.FindToolchain(pkg.Dir); !tc.Matches() {
			fmt.Fprintf(stdout, "  note: the go command here is %s, so Go's own results can differ from what the proofs say for such runes.\n", tc.Describe())
		}
	}
	return res, nil
}

// checkImports checks the imports of the proof file of a package (issue
// #110): it can import the generated file of the package, and the generated
// files and the proof files of the packages that the Go package imports,
// directly or through others. Then the Lean imports have no cycle, as the Go
// imports have none.
func (p *project) checkImports(pkg *goPackage, path, src string) error {
	deps := map[string]bool{}
	for _, d := range pkg.Deps {
		deps[d] = true
	}
	own := rawModule(pkg.names().GenModule)
	for _, imp := range leanImports(src) {
		raw := rawModule(imp)
		o, ok := p.modules[raw]
		if !ok || raw == own || deps[o.ImportPath] {
			continue
		}
		if o.ImportPath == pkg.ImportPath {
			return fmt.Errorf("%s: import %s: a proof file cannot import itself", displayPath(path), imp)
		}
		return fmt.Errorf("%s: import %s: package %s does not import package %s, directly or through other packages, so its proofs cannot import the Lean files of %s (this keeps the Lean imports free of cycles)",
			displayPath(path), imp, pkg.ImportPath, o.ImportPath, o.ImportPath)
	}
	return nil
}

var importRE = regexp.MustCompile(`^import\s+(\S+)`)

// leanImports gives the modules that a Lean file imports.
func leanImports(src string) []string {
	var out []string
	for _, line := range strings.Split(src, "\n") {
		if m := importRE.FindStringSubmatch(strings.TrimSpace(line)); m != nil {
			out = append(out, m[1])
		}
	}
	return out
}

// rawModule gives the parts of a Lean module name without «», joined by /:
// «go-toml».x.x_gen is go-toml/x/x_gen.
func rawModule(name string) string {
	var parts []string
	var b strings.Builder
	in := false
	for _, r := range name {
		switch {
		case r == '«':
			in = true
		case r == '»':
			in = false
		case r == '.' && !in:
			parts = append(parts, b.String())
			b.Reset()
		default:
			b.WriteRune(r)
		}
	}
	return strings.Join(append(parts, b.String()), "/")
}

var rootsRE = regexp.MustCompile(`(?m)^roots\s*=\s*\[([^\]]*)\]`)
var quotedRE = regexp.MustCompile(`"((?:[^"\\]|\\.)*)"`)

// saveRoots adds the Lean modules of the packages that gen translated to the
// roots of the lakefile, so that lake build builds them. They are roots, not
// globs: Lake 4.36 cannot read a glob with a part in «» (such as
// «go-toml».x.x_gen), and it reads such a root.
func (p *project) saveRoots() error {
	path := filepath.Join(p.dir, "lakefile.toml")
	b, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	src := string(b)
	m := rootsRE.FindStringSubmatchIndex(src)
	if m == nil {
		return fmt.Errorf("%s has no roots = [...] line: add one to its [[lean_lib]] (go2lean init writes it)", displayPath(path))
	}
	set := map[string]bool{}
	for _, q := range quotedRE.FindAllStringSubmatch(src[m[2]:m[3]], -1) {
		set[q[1]] = true
	}
	n := len(set)
	for _, r := range p.roots {
		set[r] = true
	}
	if len(set) == n {
		return nil
	}
	return writeFile(path, src[:m[0]]+formatRoots(set)+src[m[1]:])
}

// formatRoots writes the roots of a lakefile, one module on each line.
func formatRoots(set map[string]bool) string {
	var roots []string
	for r := range set {
		roots = append(roots, r)
	}
	sort.Strings(roots)
	if len(roots) == 0 {
		return "roots = []"
	}
	var b strings.Builder
	b.WriteString("roots = [\n")
	for _, r := range roots {
		fmt.Fprintf(&b, "  %q,\n", r)
	}
	b.WriteString("]")
	return b.String()
}

//go:embed assets/CheckAxioms.lean
var checkAxioms string

// check builds the Lean modules of the packages, and then runs the axiom
// check on them, which fails on sorry, on axioms other than the standard
// three, and on a contract with no proof. It builds only the proof files of
// the packages and what they import, not the whole module.
func (p *project) check(pkgs []*goPackage, stdout, stderr io.Writer) error {
	build := []string{"lake", "build"}
	// The axiom check also lists the models of the library that the proofs
	// reach (issue #558), from the registry that this go2lean embeds.
	statusFile := filepath.Join(".lake", "go2lean", "status.tsv")
	axioms := []string{"lake", "env", "lean", "--run", filepath.Join(".lake", "go2lean", "CheckAxioms.lean"), "--status", statusFile}
	files := map[string]string{} // the file of each module
	// Only these models can have a trusted contract (issue #1328).
	for path := range p.done {
		pkg := p.pkgs[path]
		axioms = append(axioms, "--generated", pkg.names().GenModule)
		files[pkg.names().GenModule] = filepath.Join(pkg.Dir, translate.GenFile(pkg.Name))
	}
	for _, pkg := range pkgs {
		files[pkg.names().ProofModule] = filepath.Join(pkg.Dir, translate.ProofFileName(pkg.Name))
		build = append(build, pkg.names().ProofModule)
		for _, f := range []string{translate.GenFile(pkg.Name), translate.ProofFileName(pkg.Name)} {
			rel, err := filepath.Rel(p.dir, filepath.Join(pkg.Dir, f))
			if err != nil {
				return err
			}
			axioms = append(axioms, filepath.ToSlash(rel))
		}
	}
	if err := writeFile(filepath.Join(p.dir, ".lake", "go2lean", "CheckAxioms.lean"), checkAxioms); err != nil {
		return err
	}
	if err := writeFile(filepath.Join(p.dir, statusFile), string(libstatus.TSV)); err != nil {
		return err
	}
	for _, s := range [][]string{build, axioms} {
		// The command writes its output and its errors at one time, from
		// two goroutines. One lock is for both, because stdout and stderr can
		// be the same writer (issue #1501).
		var mu sync.Mutex
		var buf bytes.Buffer
		cmd := exec.Command(s[0], s[1:]...)
		cmd.Dir = p.dir
		out := &libraryProgress{w: stdout}
		cmd.Stdout = lockedWriter{&mu, io.MultiWriter(out, &buf)}
		cmd.Stderr = lockedWriter{&mu, io.MultiWriter(stderr, &buf)}
		err := cmd.Run()
		out.flush()
		if err != nil {
			if pos := goPositions(p.dir, buf.String()); len(pos) > 0 {
				fmt.Fprintln(stderr, "\nThe Go functions with errors:")
				for _, l := range pos {
					fmt.Fprintln(stderr, l)
				}
				fmt.Fprintln(stderr, "To fix a failing proof, read the docs here:", docsURL())
			}
			name := strings.Join(s[:2], " ")
			if s[1] == "env" {
				name = "the axiom check"
			}
			if d := displayPath(p.dir); d != "." {
				name = d + ": " + name
			}
			return fmt.Errorf("%s: %w%s", name, err, killedHint(err))
		}
		if s[1] == "build" {
			if err := p.checkSources(files); err != nil {
				return err
			}
		}
	}
	return nil
}

// checkSources checks that Lake built each module from its file here. Lake finds the source of a
// module by its name, and a srcDir of the lakefile can lead to another file, which go2lean did not
// write: then the proofs are about another model (issue #2014).
func (p *project) checkSources(files map[string]string) error {
	modules := slices.Sorted(maps.Keys(files))
	if len(modules) == 0 {
		return nil
	}
	args := []string{"query"}
	for _, m := range modules {
		args = append(args, "+"+m+":lean")
	}
	cmd := exec.Command("lake", args...)
	cmd.Dir = p.dir
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return fmt.Errorf("lake query, for the source file of each Lean module: %w\n%s%s", err, out, stderr.String())
	}
	got := strings.Split(strings.TrimRight(string(out), "\r\n"), "\n")
	if len(got) != len(modules) {
		return fmt.Errorf("lake query gave %d source files for %d Lean modules:\n%s", len(got), len(modules), out)
	}
	for i, m := range modules {
		path := strings.TrimSpace(got[i])
		if !filepath.IsAbs(path) {
			path = filepath.Join(p.dir, path)
		}
		if !sameFile(path, files[m]) {
			return fmt.Errorf("Lake builds the module %s from %s, and not from %s: the proofs are not about the model of this Go code. Set srcDir to the directory of go.mod in the lakefile (go2lean init writes srcDir = \".\")",
				m, displayPath(path), displayPath(files[m]))
		}
	}
	return nil
}

func sameFile(a, b string) bool {
	x, err := os.Stat(a)
	if err != nil {
		return false
	}
	y, err := os.Stat(b)
	return err == nil && os.SameFile(x, y)
}

// killedHint says why the system can have killed a command, if it did: the exit
// status alone (137) does not tell a user that the memory was full (issue #1554).
func killedHint(err error) string {
	var exit *exec.ExitError
	if !errors.As(err, &exit) || exit.ExitCode() != 137 && exit.String() != "signal: killed" {
		return ""
	}
	return " (the system killed it: it is likely that there was not enough memory. The axiom check of a small package needs about 4 GB. Run one check at a time, or check fewer packages)"
}

// libraryProgress writes the output of lake to w, with one line in place of the
// lines that say that a module of the library is built: the first check of a
// project has about 90 of these before its result (issue #1593). Every other line
// stays: a warning or an error of the library too, and each line about the project.
type libraryProgress struct {
	w    io.Writer
	line []byte // the last line, which has no end yet
	said bool
}

// builtLibraryRE is a line of lake for a module of the library that is built with
// nothing to say about it: a warning has another mark than this one.
var builtLibraryRE = regexp.MustCompile(`^✔ \[\d+/\d+\] (?:Built|Replayed|Ran) Go2Lean(?:[.:][\w.:]*)? ?(?:\([^()]*\))?\r?\n$`)

func (p *libraryProgress) Write(b []byte) (int, error) {
	p.line = append(p.line, b...)
	for {
		i := bytes.IndexByte(p.line, '\n')
		if i < 0 {
			return len(b), nil
		}
		line := p.line[:i+1]
		p.line = p.line[i+1:]
		if builtLibraryRE.Match(line) {
			if p.said {
				continue
			}
			p.said = true
			line = []byte("Building the Lean library of go2lean. This happens once for each version, and takes a minute or more.\n")
		}
		if _, err := p.w.Write(line); err != nil {
			return 0, err
		}
	}
}

// flush writes a last line that has no end.
func (p *libraryProgress) flush() {
	_, _ = p.w.Write(p.line)
	p.line = nil
}

// lockedWriter holds mu while it writes to w.
type lockedWriter struct {
	mu *sync.Mutex
	w  io.Writer
}

func (l lockedWriter) Write(p []byte) (int, error) {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.w.Write(p)
}

// genAndCheck runs gen (and check, if check is true) on the packages, with
// the Lake project of the module of each.
func genAndCheck(pkgs []*goPackage, check bool, stdout, stderr io.Writer) error {
	var order []string
	byMod := map[string][]*goPackage{}
	for _, pkg := range pkgs {
		d := pkg.Module.Dir
		if _, ok := byMod[d]; !ok {
			order = append(order, d)
		}
		byMod[d] = append(byMod[d], pkg)
	}
	var projects []*project
	for _, d := range order {
		p, err := openProject(d, byMod[d][0].Module.Path)
		if err != nil {
			return err
		}
		for _, pkg := range byMod[d] {
			if err := p.genTarget(pkg, stdout); err != nil {
				return err
			}
		}
		if err := p.saveRoots(); err != nil {
			return err
		}
		projects = append(projects, p)
	}
	if !check {
		return nil
	}
	for i, p := range projects {
		if err := p.check(byMod[order[i]], stdout, stderr); err != nil {
			return err
		}
	}
	return nil
}

// moduleRoot gives the directory of the go.mod of dir, and the module path.
func moduleRoot(dir string) (root, modPath string, err error) {
	cmd := exec.Command("go", "list", "-m", "-json=Path,Dir")
	cmd.Dir = dir
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return "", "", fmt.Errorf("go list -m: %v\n%s", err, stderr.String())
	}
	var m struct{ Path, Dir string }
	if err := json.Unmarshal(out, &m); err != nil {
		return "", "", fmt.Errorf("go list -m: %v (is %s in a Go workspace? run go2lean in the directory of one module)", err, dir)
	}
	return m.Dir, m.Path, nil
}

// displayPath gives path relative to the current directory, if it is in it.
func displayPath(path string) string {
	wd, err := os.Getwd()
	if err != nil {
		return path
	}
	if rel, err := filepath.Rel(wd, path); err == nil && !strings.HasPrefix(rel, "..") {
		return rel
	}
	return path
}
