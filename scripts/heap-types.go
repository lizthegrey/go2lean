//go:build ignore

// The struct types of the pinned survey modules that need //lean:heap, and what stops
// the mark on each of them (#1566).
//
//	go run scripts/heap-types.go            compare with scripts/heap-types.tsv
//	go run scripts/heap-types.go -update    write it
//
// The survey marks no type, so scripts/pointers-standin.go does not see the work on
// //lean:heap. A second number, with the types of this list marked, will show it. It
// starts when the first type passes.
//
// The list has a rule, so that nobody can add a type to raise the number: it has each
// struct type of the 25 pinned modules (needs-survey.sh) to which a pointer in a cycle
// of its own fields points. That is next *T, kids []*T, or a way through other types of
// the package. A type of a test file is not in it.
//
// The script marks all of them in a copy of the module, and runs go2lean needs. A type
// passes if go2lean refuses neither its declaration nor a use of it as a value: a mark
// that go2lean refuses on the real code does not count. "passes" says nothing about the
// functions that use the type. go2lean looks at nothing else of a generic type, so more
// can stop it than the file says.
//
// It needs go and the network the first time, as needs-survey.sh does.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"log"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

const listFile = "scripts/heap-types.tsv"

const head = `# The struct types of the pinned survey modules that a pointer in a cycle of their own
# fields points to, and what stops //lean:heap on each: module, file, type, and "passes"
# or the reasons. A generic type can have more reasons: go2lean stops at that one.
# scripts/heap-types.go makes this file. Do not edit it by hand.
`

type heapType struct{ module, file, name, why string }

func (h heapType) String() string {
	return strings.Join([]string{h.module, h.file, h.name, h.why}, "\t")
}

func main() {
	log.SetFlags(0)
	update := flag.Bool("update", false, "write "+listFile)
	flag.Parse()
	os.Setenv("GOTOOLCHAIN", "go1.24.11")
	os.Setenv("GOWORK", "off")
	work, err := os.MkdirTemp("", "heap-types")
	check(err)
	defer os.RemoveAll(work)
	bin := filepath.Join(work, "go2lean")
	run(".", "go", "build", "-o", bin, "./cmd/go2lean")

	script, err := os.ReadFile("scripts/needs-survey.sh")
	check(err)
	m := regexp.MustCompile(`(?s)\nmodules='(.*?)'`).FindSubmatch(script)
	if m == nil {
		log.Fatal("no list of modules in needs-survey.sh")
	}
	var all []heapType
	passes := 0
	mods := strings.Fields(string(m[1]))
	slices.Sort(mods)
	for i, mod := range mods {
		for _, h := range module(bin, filepath.Join(work, fmt.Sprint(i)), mod) {
			if h.why == "passes" {
				passes++
			}
			all = append(all, h)
		}
	}
	var b strings.Builder
	b.WriteString(head)
	for _, h := range all {
		fmt.Fprintln(&b, h)
	}
	fmt.Printf("%d of %d types pass\n", passes, len(all))
	if *update {
		check(os.WriteFile(listFile, []byte(b.String()), 0o644))
		return
	}
	old, err := os.ReadFile(listFile)
	check(err)
	if string(old) == b.String() {
		return
	}
	was, is := strings.Split(string(old), "\n"), strings.Split(b.String(), "\n")
	for _, l := range was {
		if !slices.Contains(is, l) {
			fmt.Println("-", l)
		}
	}
	for _, l := range is {
		if !slices.Contains(was, l) {
			fmt.Println("+", l)
		}
	}
	log.Fatalf("%s is not up to date: run with -update", listFile)
}

func check(err error) {
	if err != nil {
		log.Fatal(err)
	}
}

func run(dir, name string, args ...string) []byte {
	cmd := exec.Command(name, args...)
	cmd.Dir = dir
	cmd.Stderr = io.Discard
	out, err := cmd.Output()
	if err != nil && len(out) == 0 {
		log.Fatalf("%s %s in %s: %v", name, strings.Join(args, " "), dir, err)
	}
	return out
}

// place is a type declaration in a module: its file and line.
type place struct {
	file, name string
	line       int
}

func module(bin, dir, mod string) []heapType {
	name, _, _ := strings.Cut(mod, "@")
	var dl struct{ Dir string }
	check(json.Unmarshal(run(".", "go", "mod", "download", "-json", mod), &dl))
	check(os.CopyFS(dir, os.DirFS(dl.Dir)))
	check(filepath.WalkDir(dir, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		return os.Chmod(p, 0o755)
	}))
	if _, err := os.Stat(filepath.Join(dir, "go.mod")); err != nil {
		check(os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module "+name+"\n\ngo 1.24\n"), 0o644))
	}
	if name == "gopkg.in/yaml.v3" {
		run(dir, "go", "mod", "download", "-json", "gopkg.in/check.v1") // it has no checksum for it
	}
	places := selfTypes(dir)
	if len(places) == 0 {
		return nil
	}
	for _, p := range places {
		// The mark takes the place of the line before the type, a comment or an empty
		// line, so that no line moves.
		file := filepath.Join(dir, p.file)
		src, err := os.ReadFile(file)
		check(err)
		lines := strings.Split(string(src), "\n")
		if l := strings.TrimSpace(lines[p.line-2]); l != "" && !strings.HasPrefix(l, "//") {
			log.Fatalf("%s:%d: no line for the mark", p.file, p.line)
		}
		lines[p.line-2] = "//lean:heap"
		check(os.WriteFile(file, []byte(strings.Join(lines, "\n")), 0o644))
	}
	var rep struct {
		// All the sections with errors: the constructs, the types and functions of the
		// library with no model, and the types of other modules.
		Unsupported, Models, OtherModules []struct {
			Name      string
			Positions []string
		}
		Other    []struct{ Message, Position string }
		Packages []struct{ Dir, Error string }
	}
	check(json.Unmarshal(run(dir, bin, "needs", "-json", "-all", "./..."), &rep))
	// go2lean finds nothing in a package that it cannot load, so its types would pass.
	for _, p := range rep.Packages {
		if p.Error != "" {
			log.Fatalf("%s: go2lean cannot load %s: %s", name, p.Dir, p.Error)
		}
	}
	var out []heapType
	for _, p := range places {
		why := map[string]int{}
		decl := fmt.Sprintf("%s:%d:", p.file, p.line)
		use := regexp.MustCompile(`(a value|\*p) of the //lean:heap type ` + regexp.QuoteMeta(p.name) + `\b`)
		for _, u := range slices.Concat(rep.Unsupported, rep.Models, rep.OtherModules) {
			for _, pos := range u.Positions {
				switch {
				case use.MatchString(u.Name) && filepath.Dir(pos) == filepath.Dir(p.file):
					why["use: "+use.FindStringSubmatch(u.Name)[1]+" of it"]++
				case strings.HasPrefix(pos, decl):
					why[reason(u.Name)]++
				}
			}
		}
		for _, o := range rep.Other {
			if strings.HasPrefix(o.Position, decl) {
				why[reason(o.Message)]++
			}
		}
		text := "passes"
		if len(why) > 0 {
			var l []string
			for _, k := range slices.Sorted(maps.Keys(why)) {
				l = append(l, fmt.Sprintf("%s (%d)", k, why[k]))
			}
			text = strings.Join(l, "; ")
		}
		out = append(out, heapType{name, p.file, p.name, text})
	}
	return out
}

// reason is the text of an error of a declaration with no names of fields.
func reason(s string) string {
	if _, kind, ok := strings.Cut(s, ": "); ok && strings.HasPrefix(s, "the field ") {
		s = kind
	}
	s, _, _ = strings.Cut(s, " (")
	return strings.TrimPrefix(s, "//lean:heap on ")
}

// selfTypes gives the types of the list in the module in dir.
func selfTypes(dir string) []place {
	var out []place
	dec := json.NewDecoder(strings.NewReader(string(run(dir, "go", "list", "-e", "-json=Dir,GoFiles,ImportPath", "./..."))))
	for dec.More() {
		var p struct {
			Dir, ImportPath string
			GoFiles         []string
		}
		check(dec.Decode(&p))
		fset := token.NewFileSet()
		var files []*ast.File
		for _, f := range p.GoFiles {
			a, err := parser.ParseFile(fset, filepath.Join(p.Dir, f), nil, parser.SkipObjectResolution)
			check(err)
			files = append(files, a)
		}
		// An import that does not load leaves its types out. A cycle is in one package,
		// so it does not go through them.
		conf := types.Config{Importer: importer.ForCompiler(fset, "source", nil), Error: func(error) {}, FakeImportC: true}
		info := &types.Info{Defs: map[*ast.Ident]types.Object{}}
		conf.Check(p.ImportPath, fset, files, info)
		for _, f := range files {
			ast.Inspect(f, func(n ast.Node) bool {
				ts, ok := n.(*ast.TypeSpec)
				if !ok {
					_, isFunc := n.(*ast.FuncDecl)
					return !isFunc
				}
				obj, _ := info.Defs[ts.Name].(*types.TypeName)
				if obj == nil || obj.IsAlias() {
					return false
				}
				if st, ok := obj.Type().Underlying().(*types.Struct); ok && pointsTo(st, obj, map[types.Type]bool{}) {
					pos := fset.Position(ts.Pos())
					rel, err := filepath.Rel(dir, pos.Filename)
					check(err)
					out = append(out, place{rel, ts.Name.Name, pos.Line})
				}
				return false
			})
		}
	}
	return out
}

// pointsTo tells if a value of the type ty reaches a pointer to obj, through the types
// of the package of obj.
func pointsTo(ty types.Type, obj *types.TypeName, seen map[types.Type]bool) bool {
	switch u := types.Unalias(ty).(type) {
	case *types.Named:
		u = u.Origin()
		if u.Obj().Pkg() != obj.Pkg() || seen[u] {
			return false
		}
		seen[u] = true
		return pointsTo(u.Underlying(), obj, seen)
	case *types.Pointer:
		if n, ok := types.Unalias(u.Elem()).(*types.Named); ok && n.Obj() == obj {
			return true
		}
		return pointsTo(u.Elem(), obj, seen)
	case *types.Slice:
		return pointsTo(u.Elem(), obj, seen)
	case *types.Array:
		return pointsTo(u.Elem(), obj, seen)
	case *types.Map:
		return pointsTo(u.Key(), obj, seen) || pointsTo(u.Elem(), obj, seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if pointsTo(u.Field(i).Type(), obj, seen) {
				return true
			}
		}
	}
	return false
}
