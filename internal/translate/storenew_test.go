package translate

import (
	"bytes"
	"go/ast"
	"go/format"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
	"testing"
)

// TestLowerStoreInNew checks which statements lowerStoreInNew changes. A program that
// it must not change can do something else in Go after the change, so each limit of
// storeInNew has a case. The other checks refuse some of these programs too, and a
// golden would not show that a limit is lost.
func TestLowerStoreInNew(t *testing.T) {
	const head = `package p

type P *T
type Emb struct{ e *T }
type T struct {
	n    int
	f, g *T
	q    P
	Emb
}

func fn(p, q *T, x, y T) (r *T) {
`
	for _, c := range []struct {
		name, body, want string // want is "" if nothing changes
	}{
		{"new", "v := new(T); v.f = p; *v.f = x; r = v", "v := new(T); *p = x; v.f = p; r = v"},
		{"literal", "v := &T{n: 1}; v.f = p; *v.f = x; r = v", "v := &T{n: 1}; *p = x; v.f = p; r = v"},
		{"block", "if x.n > 0 { v := new(T); v.f = p; *v.f = x; r = v }", "if x.n > 0 { v := new(T); *p = x; v.f = p; r = v }"},
		{"case", "switch { case x.n > 0: v := new(T); v.f = p; *v.f = x; r = v }", "switch { case x.n > 0: v := new(T); *p = x; v.f = p; r = v }"},
		// The caller has the struct: the write can change q.f itself, if p is q.
		{"not new", "v := q; v.f = p; *v.f = x; r = v", ""},
		{"set again", "v := new(T); v = q; v.f = p; *v.f = x; r = v", ""},
		{"not defined here", "var v *T; v = new(T); v.f = p; *v.f = x; r = v", ""},
		{"another struct", "v := new(T); q.f = p; *q.f = x; r = v", ""},
		{"store in another struct", "v := new(T); q.f = p; *v.f = x; r = v", ""},
		{"write of another struct", "v := new(T); v.f = p; *q.f = x; r = v", ""},
		{"another field", "v := &T{g: q}; v.f = p; *v.g = x; r = v", ""},
		// The write needs v.f, or the value is v.
		{"the value of the pointer", "v := new(T); v.f = p; *v.f = *p; r = v", ""},
		{"the value of the field", "v := new(T); v.f = p; *v.f = *v.f; r = v", ""},
		{"a call", "v := new(T); v.f = p; *v.f = *id(v); r = v", ""},
		{"the struct in itself", "v := new(T); v.f = v; *v.f = x; r = v", ""},
		{"a part of the pointer", "v := new(T); v.f = p.f; *v.f = x; r = v", ""},
		{"a part of the memory", "v := new(T); v.f = p; v.f.n = y.n; r = v", ""},
		{"a deep field", "v := new(T); v.f = p; *v.f.f = x; r = v", ""},
		{"a field of an embedded struct", "v := new(T); v.e = p; *v.e = x; r = v", ""},
		{"a named pointer", "v := new(T); v.q = p; *v.q = x; r = v", ""},
		{"a statement between", "v := new(T); v.f = p; p = q; *v.f = x; r = v", ""},
		{"two values", "v := new(T); v.f, r = p, q; *v.f = x; r = v", ""},
		{"add", "a := 1; v := &struct{ f *int }{}; v.f = &a; *v.f += 1; r = q", ""},
	} {
		src := head + "\t" + strings.ReplaceAll(c.body, "; ", "\n") + "\n\treturn\n}\n\nfunc id(p *T) *T { return p }\n"
		fset := token.NewFileSet()
		f, err := parser.ParseFile(fset, "p.go", src, 0)
		if err != nil {
			t.Fatalf("%s: %v", c.name, err)
		}
		info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{}}
		if _, err := (&types.Config{Importer: importer.Default()}).Check("p", fset, []*ast.File{f}, info); err != nil {
			t.Fatalf("%s: %v", c.name, err)
		}
		body := func() string {
			var b bytes.Buffer
			for _, d := range f.Decls {
				if fd, ok := d.(*ast.FuncDecl); ok && fd.Name.Name == "fn" {
					if err := format.Node(&b, fset, fd.Body); err != nil {
						t.Fatalf("%s: %v", c.name, err)
					}
				}
			}
			return strings.Join(strings.Fields(b.String()), " ")
		}
		old := body()
		undo := lowerStoreInNew(info, []*ast.File{f})
		if (undo != nil) != (c.want != "") {
			t.Errorf("%s: changed is %v: %s", c.name, undo != nil, body())
			continue
		}
		if undo == nil {
			continue
		}
		if got, want := body(), "{ "+strings.Join(strings.Fields(strings.ReplaceAll(c.want, ";", "")), " ")+" return }"; got != want {
			t.Errorf("%s:\n got %s\nwant %s", c.name, got, want)
		}
		// The positions go up, as in a file: other checks compare them.
		last := token.NoPos
		ast.Inspect(f, func(n ast.Node) bool {
			if s, ok := n.(ast.Stmt); ok && s.Pos() < last {
				t.Errorf("%s: a statement is before the one in front of it", c.name)
			} else if ok {
				last = s.Pos()
			}
			return true
		})
		if undo(); body() != old {
			t.Errorf("%s: undo gives %s", c.name, body())
		}
	}
}
