//go:build ignore

// The stand-in number of the README area "Pointers and shared state" (#1566).
//
//	scripts/needs-survey.sh OUT && go run scripts/pointers-standin.go OUT
//
// The stand-in is a pair: a share, and the number of functions that translate. The
// share alone can go up when functions stop translating for a reason of another
// area, because they leave both counts.
//
// It reads the raw output of needs-survey.sh for the pinned modules, and counts
// functions, not places: one function can have many places, and a place that gets
// another error is still an error.
//
//   - in the area: a function with a pointer, a slice or a map in its receiver,
//     parameters or results, or a body with &x, new, make, or such a type;
//   - passes: it is in the area, and the model has it: it has no error, and neither has
//     a function of the package that it calls, also through others;
//   - stopped: it is in the area, and each error of its body, of the types, the variables
//     and the constants that it uses, and of these functions is one of the area
//     (areaPlace), so nothing else stops it.
//
// A function that is called only through an interface (Less, for sort.Sort) is missed, so
// some functions that pass are not in the model: 2 of 738 on 1 January 2027.
//
// The share is passes / (passes + stopped). A function with a place of another
// area (a library call with no model, an interface, a type of another module, a loop
// with no //lean:decreases) is in neither: it says nothing about pointers. So it
// is not the share of functions that translate: that is passes / in the area.
//
// A function that passes has a model, and not a proof. The modules have no
// //lean:heap, so a list that go2lean accepts with the mark counts as stopped.
//
// scripts/pointers-standin.tsv has the functions that passed at the baseline, one on
// a line. The script names each one that does not pass now, and the new ones. A
// function that go2lean refuses on purpose has the issue of the soundness fix in the
// last column. Each other one that is lost is a regression: the exit status is 1.
package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/build"
	"go/parser"
	"go/token"
	"log"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// areaPlace are the errors of the area with no rule of shared memory in the
// output of go2lean needs. An error with a rule is always one of the area. A call of
// a function value that go2lean does not see is one if it can change, or gets, a
// package-level variable: without the shared state there is no error.
var areaPlace = regexp.MustCompile(`package-level variable|^a call of a function that writes an argument|^a type that contains itself|^structs that contain each other|^a generic struct that contains itself|^return f\(\) in a function that writes|^defer of a call that writes`)

// otherPlace are errors that name a package-level variable and are of another area: a
// function that can wait is one for concurrency, and the variable is only the reason.
var otherPlace = regexp.MustCompile(`which can acquire a mutex or an atomic, or wait for another goroutine`)

type need struct {
	Name      string         `json:"name"`
	Rules     map[string]int `json:"rules"`
	Positions []string       `json:"positions"`
}

// blocked is a function with an error, or one that calls such a function.
type blocked struct {
	Position             string
	Reasons, CallReasons []string
}

type report struct {
	Unsupported []need `json:"unsupported"`
	Models      []need `json:"models"`
	// OtherModules are types of a third-party module, and Other are errors of
	// another kind, almost all a missing //lean:decreases.
	OtherModules []need `json:"otherModules"`
	Other        []struct{ Position string }
	Functions    []struct {
		Dir              string
		Total            int
		BlockedFunctions []blocked
		LeftOut          []blocked
	}
}

// baselineFile has the module, the file, the function and the issue of the soundness
// fix that refuses it, if there is one.
const baselineFile = "scripts/pointers-standin.tsv"

type counts struct{ total, lifted, area, passes, stopped, mixed, other int }

func main() {
	if len(os.Args) != 2 {
		log.Fatal("usage: go run scripts/pointers-standin.go OUT_DIR (of scripts/needs-survey.sh)")
	}
	script, err := os.ReadFile("scripts/needs-survey.sh")
	if err != nil {
		log.Fatal(err)
	}
	var sum counts
	pass := map[string]bool{}
	fmt.Printf("%-34s %6s %6s %7s %8s %7s\n", "module", "funcs", "area", "passes", "stopped", "share")
	for _, m := range regexp.MustCompile(`(?m)^(?:modules=')?([\w./-]+\.[\w./-]+@v[\w.-]+)'?$`).FindAllStringSubmatch(string(script), -1) {
		c := module(os.Args[1], m[1], pass)
		show(strings.SplitN(m[1], "/", 2)[1], c)
		sum = counts{sum.total + c.total, sum.lifted + c.lifted, sum.area + c.area, sum.passes + c.passes, sum.stopped + c.stopped, sum.mixed + c.mixed, sum.other + c.other}
	}
	show("all", sum)
	fmt.Printf("\nshare: %d of %d = %.2f%%\n", sum.passes, sum.passes+sum.stopped, share(sum.passes, sum.passes+sum.stopped))
	fmt.Printf("functions that translate: %d of %d = %.2f%%\n", sum.passes, sum.area, share(sum.passes, sum.area))
	fmt.Printf("function literals counted with their function: %d\n", sum.lifted)
	fmt.Printf("stopped by the area and by something else: %d; only by something else: %d\n", sum.mixed, sum.other)
	if compare(pass) > 0 {
		os.Exit(1)
	}
}

// compare prints the difference between the functions that pass and those of the
// baseline, and gives the number that is lost with no issue.
func compare(pass map[string]bool) int {
	text, err := os.ReadFile(baselineFile)
	if err != nil {
		log.Fatal(err)
	}
	base, refused := map[string]bool{}, map[string]int{}
	var lost, back []string
	for line := range strings.Lines(string(text)) {
		line = strings.TrimRight(line, "\n")
		if strings.HasPrefix(line, "#") {
			continue
		}
		i := strings.LastIndex(line, "\t")
		id, issue := line[:i], line[i+1:]
		base[id] = true
		switch {
		case pass[id] && issue != "":
			back = append(back, id+" ("+issue+")")
		case pass[id]:
		case issue != "":
			refused[issue]++
		default:
			lost = append(lost, id)
		}
	}
	var gained []string
	for id := range pass {
		if !base[id] {
			gained = append(gained, id)
		}
	}
	slices.Sort(gained)
	fmt.Printf("\nbaseline: %d functions translate\n", len(base))
	for _, issue := range slices.Sorted(maps.Keys(refused)) {
		fmt.Printf("  %d refused on purpose since then: %s\n", refused[issue], issue)
	}
	list := func(what string, ids []string) {
		fmt.Printf("  %d %s\n", len(ids), what)
		for _, id := range ids {
			fmt.Printf("    %s\n", strings.ReplaceAll(id, "\t", " "))
		}
	}
	list("new", gained)
	list("translate again, but have an issue in "+baselineFile, back)
	list("lost with no issue: a regression", lost)
	return len(lost)
}

func share(a, b int) float64 {
	if b == 0 {
		return 0
	}
	return 100 * float64(a) / float64(b)
}

func show(name string, c counts) {
	fmt.Printf("%-34s %6d %6d %7d %8d %6.1f%%\n", name, c.total, c.area, c.passes, c.stopped, share(c.passes, c.passes+c.stopped))
}

// fn is a function with a body: its lines, and what its places are.
type fn struct {
	from, to                    token.Position
	inArea, blocked, area, rest bool
	name                        string // T.M for a method
}

func module(out, mod string, pass map[string]bool) counts {
	name, _, _ := strings.Cut(mod, "@")
	raw, err := os.ReadFile(filepath.Join(out, "raw", strings.ReplaceAll(name, "/", "_")+".json"))
	if err != nil {
		log.Fatal(err)
	}
	var rep report
	if err := json.Unmarshal(raw, &rep); err != nil {
		log.Fatalf("%s: %v", name, err)
	}
	b, err := exec.Command("go", "mod", "download", "-json", mod).Output()
	var dl struct{ Dir string }
	if err != nil || json.Unmarshal(b, &dl) != nil {
		log.Fatalf("%s: go mod download: %v", mod, err)
	}
	var c counts
	files := map[string][]*fn{}
	for _, p := range rep.Functions {
		n := 0
		for file, fns := range functions(dl.Dir, p.Dir) {
			files[file] = fns
			n += len(fns)
		}
		// go2lean needs also counts the function literals that it lifts to
		// functions. Here they are a part of the function around them.
		c.lifted += p.Total - n
		c.total += n
	}
	at := func(pos string, do func(*fn)) {
		s := strings.Split(pos, ":")
		if len(s) < 3 {
			return
		}
		line, _ := strconv.Atoi(s[1])
		col, _ := strconv.Atoi(s[2])
		for _, f := range files[filepath.Clean(s[0])] {
			if (line > f.from.Line || line == f.from.Line && col >= f.from.Column) && (line < f.to.Line || line == f.to.Line && col <= f.to.Column) {
				do(f)
			}
		}
	}
	ruled := map[string]bool{}
	for _, u := range rep.Unsupported {
		ruled[u.Name] = ruled[u.Name] || len(u.Rules) > 0
	}
	mine := func(name string) bool {
		return ruled[name] || areaPlace.MatchString(name) && !otherPlace.MatchString(name)
	}
	for _, p := range rep.Functions {
		if p.LeftOut == nil {
			log.Fatalf("%s: no leftOut: the output is of an older go2lean", name)
		}
		for _, bf := range append(p.BlockedFunctions, p.LeftOut...) {
			if len(bf.Reasons)+len(bf.CallReasons) == 0 {
				log.Fatalf("%s: a blocked function with no reasons: the output is of an older go2lean", name)
			}
			// Also an error of a type that the function uses: no place of the function has it.
			at(bf.Position, func(f *fn) {
				f.blocked = true
				for _, r := range append(bf.Reasons, bf.CallReasons...) {
					f.area, f.rest = f.area || mine(r), f.rest || !mine(r)
				}
			})
		}
	}
	for _, u := range rep.Unsupported {
		for _, pos := range u.Positions {
			at(pos, func(f *fn) { f.area, f.rest = f.area || mine(u.Name), f.rest || !mine(u.Name) })
		}
	}
	for _, u := range append(rep.Models, rep.OtherModules...) {
		for _, pos := range u.Positions {
			at(pos, func(f *fn) { f.rest = true })
		}
	}
	for _, o := range rep.Other {
		at(o.Position, func(f *fn) { f.rest = true })
	}
	for file, fns := range files {
		for _, f := range fns {
			if !f.inArea {
				continue
			}
			c.area++
			switch {
			case !f.blocked:
				c.passes++
				pass[name+"\t"+file+"\t"+f.name] = true
			case f.area && !f.rest:
				c.stopped++
			case f.area:
				c.mixed++
			default:
				c.other++
			}
		}
	}
	return c
}

// functions gives the functions of the package in dir, by file.
func functions(root, dir string) map[string][]*fn {
	ctx := build.Default
	ctx.CgoEnabled = false
	pkg, err := ctx.ImportDir(filepath.Join(root, dir), 0)
	if err != nil {
		log.Fatal(err)
	}
	out := map[string][]*fn{}
	for _, name := range pkg.GoFiles {
		fset := token.NewFileSet()
		file, err := parser.ParseFile(fset, filepath.Join(root, dir, name), nil, parser.ParseComments)
		if err != nil {
			log.Fatal(err)
		}
		key := filepath.Clean(filepath.Join(dir, name))
		seen := map[string]int{}
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			out[key] = append(out[key], &fn{from: fset.Position(fd.Pos()), to: fset.Position(fd.End()), inArea: inArea(fd), name: funcName(fd, seen)})
		}
	}
	return out
}

// funcName names a function of a file: T.M for a method, and init#2 for the second
// init.
func funcName(fd *ast.FuncDecl, seen map[string]int) string {
	name := fd.Name.Name
	if fd.Recv != nil {
		ast.Inspect(fd.Recv.List[0].Type, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if ok && !strings.Contains(name, ".") {
				name = id.Name + "." + name
			}
			return !strings.Contains(name, ".")
		})
	}
	seen[name]++
	if n := seen[name]; n > 1 {
		name += "#" + strconv.Itoa(n)
	}
	return name
}

// inArea tells if the function has a pointer, a slice or a map, as far as its
// text says.
func inArea(fd *ast.FuncDecl) bool {
	found := false
	ast.Inspect(fd, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.StarExpr, *ast.MapType:
			found = true // also *p in the body
		case *ast.ArrayType:
			found = found || n.Len == nil
		case *ast.UnaryExpr:
			found = found || n.Op == token.AND
		case *ast.CallExpr:
			if id, ok := n.Fun.(*ast.Ident); ok && (id.Name == "new" || id.Name == "make") {
				found = true
			}
		}
		return !found
	})
	return found
}
