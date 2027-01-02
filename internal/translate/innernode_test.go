package translate

import (
	"errors"
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/printer"
	"go/token"
	"go/types"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// innerSource gives the text of src after lowerInnerNodes, and why it keeps a field.
func innerSource(t *testing.T, src string) (string, map[string]string) {
	t.Helper()
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
	}
	check := func() (*types.Package, *types.Info, error) {
		info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{},
			Selections: map[*ast.SelectorExpr]*types.Selection{}, Instances: map[*ast.Ident]types.Instance{}}
		pkg, err := (&types.Config{Importer: importer.ForCompiler(fset, "source", nil)}).Check("p", fset, []*ast.File{f}, info)
		return pkg, info, err
	}
	pkg, info, err := check()
	if err != nil {
		t.Fatal(err)
	}
	text := func() string {
		clean := *f
		clean.Comments = nil
		var b strings.Builder
		if err := printer.Fprint(&b, fset, &clean); err != nil {
			t.Fatal(err)
		}
		return b.String()
	}
	before := text()
	in, undo := lowerInnerNodes(fset, pkg, info, []*ast.File{f})
	after, why := text(), maps.Clone(in.why)
	if undo != nil {
		if _, _, err := check(); err != nil {
			t.Errorf("the new file does not type-check: %v\n%s", err, after)
		}
		if undo(errors.New("")); text() != before {
			t.Errorf("undo does not give the file back:\n%s", text())
		}
	}
	return after, why
}

// The rewrite of lowerInnerNodes is in the trust base, so this test runs each program of
// testdata/innerrun and its rewritten text in Go, on the same inputs.
func TestInnerNodesRun(t *testing.T) {
	t.Parallel()
	src, err := os.ReadFile(filepath.Join("testdata", "innerrun", "programs.go"))
	if err != nil {
		t.Fatal(err)
	}
	text, why := innerSource(t, string(src))
	if len(why) > 0 || !regexp.MustCompile(`root\s+\*node\[K, V\]`).MatchString(text) || !regexp.MustCompile(`from, to\s+\*point`).MatchString(text) || regexp.MustCompile(`&\(?\w+(\.list)?\.(root|from|to)\b`).MatchString(text) {
		t.Errorf("the fields are not pointers: %v\n%s", why, text)
	}
	var tables strings.Builder
	for _, pkg := range []string{"p", "q"} {
		fmt.Fprintf(&tables, "var %sFuncs = map[string]fn{\n", pkg)
		for _, m := range regexp.MustCompile(`(?m)^func (C\d+)\(`).FindAllStringSubmatch(string(src), -1) {
			fmt.Fprintf(&tables, "\t%q: %s.%s,\n", m[1], pkg, m[1])
		}
		tables.WriteString("}\n")
	}
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod":  "module lifted\n\ngo 1.24\n",
		"main.go": liftRunMain + tables.String(),
		"p/p.go":  string(src),
		"q/q.go":  strings.Replace(text, "package p", "package q", 1),
	} {
		if err := os.MkdirAll(filepath.Dir(filepath.Join(dir, name)), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.Command("go", "run", ".")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil || string(out) != "" {
		t.Errorf("the programs differ: %v\n%s\n%s", err, out, text)
	}
}

// A name of the function can hide the type of the node. Then the field stays.
func TestInnerNodeHiddenName(t *testing.T) {
	t.Parallel()
	src := `package p

//lean:heap
type point struct{ x int }

//lean:heap
type span struct{ from point }

func F(a int) *span {
	point := a
	s := new(span)
	s.from.x = point
	return s
}
`
	_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
	if err == nil || !strings.Contains(err.Error(), "(the code with a pointer does not type-check: p.go:11:") {
		t.Errorf("got %v", err)
	}
}
