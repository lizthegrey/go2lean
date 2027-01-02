package translate

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestCopyNodes checks the copy of the nodes of another package (issue #1850). Run with
// -update to write the expected files.
func TestCopyNodes(t *testing.T) {
	for _, pkg := range []string{"q", "p", "r", "two", "both", "top"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "copynodes", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}

// TestCopyNodesReject has what the copy cannot have: then the node is an error, with the
// reason.
func TestCopyNodesReject(t *testing.T) {
	t.Parallel()
	const node = `//lean:heap
type Node struct {
	V    int
	Next *Node
}
`
	// The function F of the importer uses the node, if use has no other code.
	const use = "//lean:may_panic\nfunc F(v int) int { return lib.New(v).Get() }\n"
	tests := map[string]struct{ lib, use, want string }{
		"ok":       {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }"},
		"a struct": {lib: node + "\ntype Box struct{ n *Node }\n\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }", want: "its type Box has the node Node in it"},
		"reflect": {lib: "import \"reflect\"\n\n" + node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return reflect.TypeOf(n).NumMethod() }",
			want: "the function Get uses reflect"},
		"a variable": {lib: node + "\nvar count int\n\nfunc New(v int) *Node { count++; return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }", want: "the function New uses count"},
		"a constant": {lib: node + "\nconst one = 1\n\nfunc New(v int) *Node { return &Node{V: v + one} }\n\nfunc (n *Node) Get() int { return n.V }", want: "the function New uses one"},
		"another function": {lib: node + "\nfunc inc(v int) int { return v + 1 }\n\nfunc New(v int) *Node { return &Node{V: inc(v)} }\n\nfunc (n *Node) Get() int { return n.V }",
			want: "the function New uses the function inc, which has no node"},
		"another type": {lib: "//lean:heap\ntype Node struct{ P Pair }\n\ntype Pair struct{ a int }\n\nfunc New(v int) *Node { return &Node{P: Pair{v}} }\n\nfunc (n *Node) Get() int { return n.P.a }",
			want: "the type Node uses the type Pair, which is not //lean:heap"},
		"a method that nothing calls": {lib: node + "\nvar count int\n\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }\n\nfunc (n *Node) Count() int { return count }",
			want: "the function Count uses count"},
		"a trusted function": {lib: node + "\n//lean:trusted\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }", want: "it has a //lean:trusted"},
		"a name of its package in a contract": {lib: node + "\n//lean:requires v != New(v).V\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			want: "a contract has the name New"},
		"a name of the importer in a contract": {lib: node + "\n//lean:requires len(s) > 0\nfunc New2(s []int) *Node { return &Node{V: s[0]} }\n\nfunc (n *Node) Get() int { return n.V }",
			use:  "func len(s []int) int { return 1 }\n\n//lean:may_panic\nfunc F(s []int) int { return lib.New2(s).Get() }",
			want: "a contract has the name len"},
		"a name of the importer in the code": {lib: node + "\nfunc New2(s []int) *Node { return &Node{V: len(s)} }\n\nfunc (n *Node) Get() int { return n.V }",
			use:  "func len(s []int) int { return 1 }\n\n//lean:may_panic\nfunc F(s []int) int { return lib.New2(s).Get() }",
			want: "len in line 9 means something else with the copy"},
		"a name that the importer has": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }", use: use + "\nfunc lib_New() {}",
			want: "does not type-check: line"},
		"a local name that hides the copy": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			use:  "//lean:may_panic\nfunc F(v int) int {\n\tlib_New := func(v int) *lib.Node { return nil }\n\tif v > 3 {\n\t\treturn lib_New(v).Get()\n\t}\n\treturn lib.New(v).Get()\n}",
			want: "lib_New in line 11 means something else with the copy"},
		"an embedded node": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			use:  "type T struct{ *lib.Node }\n\n//lean:may_panic\nfunc F(v int) int { return T{lib.New(v)}.Get() }",
			want: "a struct embeds the node Node"},
		"a variable with a node": {lib: node + "\nvar top *Node\n\nfunc Put(n *Node) { top = n }\n\nfunc Bump() { top.V = 7 }\n\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			want: "its package-level variable top can have a node in it"},
		"a variable that hides a node": {lib: node + "\nvar top any\n\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			want: "its package-level variable top can have a node in it"},
		"a node that is an error": {lib: node + "\nvar last error\n\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }\n\nfunc (n *Node) Error() string { return \"\" }",
			want: "the node Node has an Error method"},
		"a variable of the importer": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			use: "var top struct{ n []*lib.Node }\n\n" + use, want: "the package-level variable top can have a node in it"},
		"a conversion": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			use: "type plain struct {\n\tV    int\n\tNext *lib.Node\n}\n\nfunc G(p *plain) *lib.Node { return (*lib.Node)(p) }\n\n" + use, want: "line 10 converts a pointer to a node"},
		"a conversion in the package": {lib: node + "\ntype plain struct {\n\tV    int\n\tNext *Node\n}\n\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return (*Node)(n).V }",
			want: "its type plain has the node Node in it"},
		"a conversion in a copy": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return (*Node)(n).V }",
			want: "converts a pointer to a node"},
		// The copy of a function with a node is one of the importer, so a value of it is an error, as
		// in the package itself. It is not for rewriteDepFuncs (#1868).
		"a function value": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc Get(n *Node) int { return n.V }\n\nfunc Put(n *Node) { n.V = 9 }\n\nfunc (n *Node) Get() int { return n.V }",
			use: "//lean:may_panic\nfunc F(v int) int { f := lib.New; return f(v).Get() }", want: "-"},
		"a function value that writes a node": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc Get(n *Node) int { return n.V }\n\nfunc Put(n *Node) { n.V = 9 }\n\nfunc (n *Node) Get() int { return n.V }",
			use: "//lean:may_panic\n//lean:ensures r == 0\nfunc F(n *lib.Node) (r int) { f := lib.Put; x := n.V; f(n); return n.V - x }", want: "-"},
		"a function value as an argument": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc Get(n *Node) int { return n.V }\n\nfunc Put(n *Node) { n.V = 9 }\n\nfunc (n *Node) Get() int { return n.V }",
			use: "//lean:may_panic\nfunc ap(f func(*lib.Node), n *lib.Node) { f(n) }\n\n//lean:may_panic\n//lean:ensures r == 0\nfunc F(n *lib.Node) (r int) { x := n.V; ap(lib.Put, n); return n.V - x }", want: "-"},
		"a function value in a field": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc Get(n *Node) int { return n.V }\n\nfunc Put(n *Node) { n.V = 9 }\n\nfunc (n *Node) Get() int { return n.V }",
			use: "type T struct{ f func(*lib.Node) int }\n\n//lean:may_panic\nfunc F(v int) int { t := T{lib.Get}; return t.f(lib.New(v)) }", want: "-"},
		"a function value that is returned": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc Get(n *Node) int { return n.V }\n\nfunc Put(n *Node) { n.V = 9 }\n\nfunc (n *Node) Get() int { return n.V }",
			use: "//lean:may_panic\nfunc F() func(*lib.Node) { return lib.Put }", want: "-"},
		"a method value": {lib: node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc Get(n *Node) int { return n.V }\n\nfunc Put(n *Node) { n.V = 9 }\n\nfunc (n *Node) Get() int { return n.V }",
			use: "//lean:may_panic\nfunc F(n *lib.Node) int { f := n.Get; n.V = 1; return f() }", want: "-"},
		"a Go version": {lib: "//go:build go1.21\n\npackage lib\n\n" + node + "\nfunc New(v int) *Node { return &Node{V: v} }\n\nfunc (n *Node) Get() int { return n.V }",
			want: "a file of it has a Go version of its own"},
	}
	for name, test := range tests {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if test.use == "" {
				test.use = use
			}
			if !strings.Contains(test.lib, "package lib") {
				test.lib = "package lib\n\n" + test.lib
			}
			dir := t.TempDir()
			for file, text := range map[string]string{
				"go.mod":     "module m\n\ngo 1.24\n",
				"lib/lib.go": test.lib,
				"use/use.go": "package use\n\nimport \"m/lib\"\n\n" + test.use,
			} {
				if err := os.MkdirAll(filepath.Dir(filepath.Join(dir, file)), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(filepath.Join(dir, file), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			_, err := Dir(filepath.Join(dir, "use"), Options{})
			if test.want == "-" { // an error of the copy, as for a function of the package itself
				if err == nil {
					t.Error("no error")
				}
			} else if test.want == "" {
				if err != nil {
					t.Error(err)
				}
			} else if err == nil || !strings.Contains(err.Error(), "go2lean cannot copy the nodes of m/lib into this package: ") || !strings.Contains(err.Error(), test.want) {
				t.Errorf("want %q, got %v", test.want, err)
			}
		})
	}
}

// A //lean:trusted function can call code that has no model. If a package of it can have a node
// of the copy, or writes one, the proof would not see the write. Each program here has a caller
// in Go for which use.F or use.G is not 0.
func TestCopyNodesTrusted(t *testing.T) {
	t.Parallel()
	const lib = "package lib\n\n//lean:heap\ntype Node struct {\n\tV    int\n\tNext *Node\n}\n\nfunc New(v int) *Node { return &Node{V: v} }\n\n//lean:may_panic\nfunc (n *Node) Set(v int) { n.V = v }\n"
	const touch = "package other\n\nimport \"m/lib\"\n\nvar Saved *lib.Node\n\nfunc Touch() {\n\tif Saved != nil {\n\t\tSaved.V++\n\t}\n}\n"
	const call = "//lean:trusted\n//lean:ensures true\nfunc T() { other.Touch() }\n\n"
	const f = "//lean:requires n != nil\n//lean:may_panic\n//lean:ensures result == 0\nfunc F(n *lib.Node) int { x := n.V; T(); return n.V - x }\n"
	const cache = "package mid\n\nimport \"m/lib\"\n\ntype Cache struct{ n *lib.Node }\n\n//lean:may_panic\nfunc New(v int) *Cache { return &Cache{lib.New(v)} }\n\n//lean:requires c != nil\n//lean:may_panic\nfunc (c *Cache) Get() int { return c.n.V }\n\nfunc (c *Cache) Node() *lib.Node { return c.n }\n"
	const g = "//lean:requires c != nil\n//lean:may_panic\n//lean:ensures result == 0\nfunc G(c *mid.Cache) int { x := c.Get(); T(%s); return c.Get() - x }\n"
	const variable = "package-level variable"
	for name, test := range map[string]struct {
		files map[string]string
		want  string
	}{
		"nothing trusted": {map[string]string{"use": "package use\n\nimport \"m/lib\"\n\n" + strings.Replace(f, "T(); ", "", 1)}, ""},
		"a variable and nothing trusted": {map[string]string{
			"other": "package other\n\nvar Saved any\n\n//lean:ensures true\nfunc One() int { return 1 }\n",
			"use":   "package use\n\nimport (\n\t\"m/lib\"\n\t\"m/other\"\n)\n\n" + strings.Replace(f, "T(); ", "other.One(); ", 1)}, ""},
		"trusted with no node": {map[string]string{
			"other": "package other\n\nvar N int\n\nfunc Touch() { N++ }\n",
			"use":   "package use\n\nimport (\n\t\"m/lib\"\n\t\"m/other\"\n)\n\n" + call + f}, ""},
		"in the importer": {map[string]string{"other": touch,
			"use": "package use\n\nimport (\n\t\"m/lib\"\n\t\"m/other\"\n)\n\n" + call + f}, variable + " Saved of m/other"},
		"in another package": {map[string]string{"other": touch,
			"far": "package far\n\nimport \"m/other\"\n\n" + call,
			"use": "package use\n\nimport (\n\t\"m/far\"\n\t\"m/lib\"\n)\n\n" + strings.Replace(f, "T()", "far.T()", 1)}, variable + " Saved of m/other"},
		"a method of the node": {map[string]string{
			"other": "package other\n\nimport \"m/lib\"\n\nvar saved []*lib.Node\n\nfunc Keep(n *lib.Node) { saved = append(saved, n) }\n\nfunc Touch() {\n\tfor _, n := range saved {\n\t\tn.Set(9)\n\t}\n}\n",
			"use":   "package use\n\nimport (\n\t\"m/lib\"\n\t\"m/other\"\n)\n\n" + call + f}, variable + " saved of m/other"},
		"a struct with the node": {map[string]string{"mid": cache,
			"other": "package other\n\nimport \"m/mid\"\n\nvar saved *mid.Cache\n\nfunc Keep(c *mid.Cache) { saved = c }\n\nfunc Touch() {\n\tif saved != nil {\n\t\tsaved.Node().V++\n\t}\n}\n",
			"use":   "package use\n\nimport (\n\t\"m/mid\"\n\t\"m/other\"\n)\n\n" + call + strings.Replace(g, "%s", "", 1)}, variable + " saved of m/other"},
		"a variable that hides it": {map[string]string{
			"other": "package other\n\nvar Saved any\n\nfunc Touch() {\n\tif s, ok := Saved.(interface{ Set(int) }); ok {\n\t\ts.Set(9)\n\t}\n}\n",
			"use":   "package use\n\nimport (\n\t\"m/lib\"\n\t\"m/other\"\n)\n\n" + call + f}, variable + " Saved of m/other"},
		"a hook": {map[string]string{
			"other": "package other\n\nvar Hook func()\n\nfunc Touch() {\n\tif Hook != nil {\n\t\tHook()\n\t}\n}\n",
			"use":   "package use\n\nimport (\n\t\"m/lib\"\n\t\"m/other\"\n)\n\n" + call + f}, variable + " Hook of m/other"},
		"a write of a field (#1876)": {map[string]string{"mid": cache,
			"use": "package use\n\nimport \"m/mid\"\n\n//lean:trusted\n//lean:ensures true\nfunc T(c *mid.Cache) { c.Node().V++ }\n\n" + strings.Replace(g, "%s", "c", 1)}, "each have a copy of the //lean:heap nodes of m/lib"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"go.mod": "module m\n\ngo 1.24\n", "lib/lib.go": lib}
			for pkg, text := range test.files {
				files[pkg+"/"+pkg+".go"] = text
			}
			_, err := Dir(filepath.Join(writeFiles(t, files), "use"), Options{})
			if test.want == "" && err != nil {
				t.Error(err)
			}
			if test.want != "" && (err == nil || !strings.Contains(err.Error(), "a //lean:trusted function in a program where ") || !strings.Contains(err.Error(), test.want)) {
				t.Errorf("want %q, got %v", test.want, err)
			}
		})
	}
}

// An error that a caller gives can write a copied node in its method, so a trusted function that
// runs it does not keep the nodes (#1885).
func TestCopyNodesOutsideError(t *testing.T) {
	t.Parallel()
	const lib = "package lib\n\n//lean:heap\ntype Node struct {\n\tV    int\n\tNext *Node\n}\n\nfunc New(v int) *Node { return &Node{V: v} }\n"
	const other = "package other\n\nvar saved error\n\nfunc Keep(e error) { saved = e }\n\nfunc Touch() {\n\tif saved != nil {\n\t\t_ = %s\n\t}\n}\n"
	const use = "package use\n\nimport (\n\t\"m/lib\"\n\t\"m/other\"\n)\n\n//lean:trusted\n//lean:ensures true\nfunc T() { other.Touch() }\n\n//lean:requires n != nil\n//lean:may_panic\nfunc F(n *lib.Node) int { T(); return n.V }\n"
	for _, test := range []struct {
		expr  string
		keeps bool
	}{{"saved.Error()", false}, {"saved == nil", true}} {
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "lib/lib.go": lib, "other/other.go": fmt.Sprintf(other, test.expr), "use/use.go": use})
		res, err := Dir(filepath.Join(dir, "use"), Options{})
		if err != nil {
			t.Fatal(err)
		}
		_, spec, _ := strings.Cut(res.Gen, "abbrev T.spec ")
		spec, _, ok := strings.Cut(spec, "axiom T.trusted")
		if keeps := strings.Contains(spec, "h.heaplib_Node = h0.heaplib_Node"); !ok || keeps != test.keeps {
			t.Errorf("%s: the contract of T keeps the nodes = %v, want %v:\n%s", test.expr, keeps, test.keeps, spec)
		}
	}
}

// A copy has a longer name than the type, and the scopes of the parameters and of the variables
// stay (#1892). Else a name in a contract means the declaration around them.
func TestCopyNodesContractNames(t *testing.T) {
	t.Parallel()
	const lib = `package linkedlist_with_a_name_that_is_longer_than_a_line_of_the_code_after_it_and_its_contract

//lean:heap
type Node struct {
	Size int
	Next *Node
}

//lean:may_panic
func New() *Node { return &Node{Size: 6} }

//lean:may_panic
func Last(n *Node, k int) *Node {
	p := n
	if k > 0 {
		var p *Node
		//lean:invariant p == nil || p.Size == 6
		//lean:decreases k
		for k > 0 {
			p = New()
			k--
		}
		return p
	}
	return p
}
`
	const lastName = "linkedlist_with_a_name_that_is_longer_than_a_line_of_the_code_after_it_and_its_contract_Last"
	const use = `package p

import list "m/linkedlist"

const size = 6

//lean:ensures result != nil && result.Size == size
func Result(size int) *list.Node { return list.New() }

//lean:ensures result != nil && result.Size == size
func Named(size int) (result *list.Node) { return list.New() }

//lean:requires size > 0 && n != nil
//lean:ensures n.Size == size
func Param(size int, n *list.Node) { n.Size = size }

type T struct{ n *list.Node }

//lean:ensures result == nil || size == 0
func (t T) Method(size int) *list.Node { return nil }

//lean:may_panic
func Local(n *list.Node, k int) *list.Node {
	p := n
	if k > 0 {
		var p *list.Node
		//lean:invariant p == nil || p.Size == size
		//lean:decreases k
		for k > 0 {
			p = list.New()
			k--
		}
		return p
	}
	return list.Last(p, k)
}
`
	dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "linkedlist/l.go": lib, "p/p.go": use})
	res, err := Dir(filepath.Join(dir, "p"), Options{})
	if err != nil {
		t.Fatal(err)
	}
	// part gives the declaration that starts with the text.
	part := func(start string) string {
		_, rest, ok := strings.Cut(res.Gen, start)
		if !ok {
			t.Fatalf("no %q in the model:\n%s", start, res.Gen)
		}
		text, _, _ := strings.Cut(rest, "\n\n")
		return text
	}
	for _, name := range []string{"Result", "Named", "Param", "T.Method"} {
		if text := part("abbrev " + name + ".spec "); !strings.Contains(text, "size.toInt") || strings.Contains(text, "= 6") {
			t.Errorf("the contract of %s does not have its parameter: %s", name, text)
		}
	}
	// In the two loops the variable of the block is p_1, and p is the one around it.
	for _, name := range []string{"Local", lastName} {
		_, loop, _ := strings.Cut(part("def "+name+" "), "invariant")
		inv, _, _ := strings.Cut(loop, "decreasing")
		if !strings.Contains(inv, "p_1") || strings.Contains(strings.ReplaceAll(inv, "p_1", ""), " p ") {
			t.Errorf("the invariant in %s has another variable: %s", name, inv)
		}
	}
}

// TestNodeCopiesOtherName moves the end of a signature as a copy without keepEnds does, and
// checks that otherName sees that a name of a contract has another declaration.
func TestNodeCopiesOtherName(t *testing.T) {
	t.Parallel()
	const src = `package p

const size, other = 6, 7

type N int

type A_name_that_is_longer_than_the_body_of_the_function = N

func F(size int) N { return 0 }
`
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	check := func() *types.Package {
		p, err := new(types.Config).Check("p", fset, []*ast.File{f}, nil)
		if err != nil {
			t.Fatal(err)
		}
		return p
	}
	before, same := check(), check()
	fd := f.Decls[len(f.Decls)-1].(*ast.FuncDecl)
	fd.Type.Results.List[0].Type.(*ast.Ident).Name = "A_name_that_is_longer_than_the_body_of_the_function"
	moved := check()

	copies := &nodeCopies{before: []*types.Package{before}}
	for _, c := range []struct {
		name, expr, want string
		copies           *nodeCopies
		pkg              *types.Package
	}{
		{"moved", "size > 0", "size", copies, moved},
		{"moved, in a selector", "size.Field > 0", "size", copies, moved},
		{"moved, a field of that name", "other.size > 0", "", copies, moved},
		{"moved, another name", "other > 0 && true", "", copies, moved},
		{"not moved", "size > 0 && other > 0 && true", "", copies, same},
		{"no copy", "size > 0", "", nil, moved},
	} {
		e, err := parser.ParseExpr(c.expr)
		if err != nil {
			t.Fatal(err)
		}
		if got := c.copies.otherName(c.pkg, e, fd.Body.Rbrace); got != c.want {
			t.Errorf("%s: otherName(%s) = %q, want %q", c.name, c.expr, got, c.want)
		}
	}
}

// A line of the other package that go2lean does not read is an error in the importer too, which has
// a copy of the contract without it.
func TestCopyNodesLostLine(t *testing.T) {
	t.Parallel()
	const lib = "package lib\n\n//lean:heap\ntype Node struct{ V int }\n\n// lean:requires v == 1\n//\n//lean:may_panic\nfunc (n *Node) Set(v int) { n.V = v }\n"
	const use = "package use\n\nimport \"m/lib\"\n\n//lean:requires n != nil\n//lean:may_panic\nfunc F(n *lib.Node) { n.Set(2) }\n"
	dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "lib/lib.go": lib, "use/use.go": use})
	_, err := Dir(filepath.Join(dir, "use"), Options{})
	if err == nil || strings.Count(err.Error(), "lib.go:6:1: go2lean does not read this line") != 1 {
		t.Errorf("want one error at lib.go:6:1, got %v", err)
	}
}
