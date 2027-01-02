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

// TestLowerLastAddress checks which addresses lowerLastAddress changes. After the change
// the pointer has memory of its own, so each other name or use of the variable has a
// case. The other checks refuse some of these programs too, and a golden would not show
// that a limit is lost.
func TestLowerLastAddress(t *testing.T) {
	const head = `package p

import (
	"strings"
	"sync"
	"time"
)

type T struct {
	n   int
	arr [2]int
	in  In
	pin *In
}
type In struct{ m int }

func (t *T) Ptr() *T  { return t }
func (t T) Val() int  { return t.n }
func (i *In) Ptr() *In { return i }

type S struct {
	p  *T
	q  *int
	t  *time.Time
	s  *S
	ps []*int
	m  map[string]*int
	l  *Lock
	b  *strings.Builder
}
type Lock struct{ mu sync.Mutex }
type G[A any] struct{ a A }

func get() (T, error) { return T{}, nil }

func fn(s *S, x T, n int, w time.Time) (r *T, i int) {
`
	for _, c := range []struct {
		name, body, want string // want is "" if nothing changes
	}{
		{"parameter", "s.p = &x", "xNew := new(T); *xNew = x; s.p = xNew"},
		{"local", "v := x; v.n = 2; s.p = &v", "v := x; v.n = 2; vNew := new(T); *vNew = v; s.p = vNew"},
		{"two results", "v, err := get(); i = len(err.Error()); s.p = &v", "v, err := get(); i = len(err.Error()); vNew := new(T); *vNew = v; s.p = vNew"},
		{"define", "v := x; p := &v; r = p", "v := x; p := new(T); *p = v; r = p"},
		{"the name of the variable", "if n > 0 { x := &x; r = x }", "if n > 0 { xNew := new(T); *xNew = x; x := xNew; r = x }"},
		{"a copy that is given", "v := x; p := &v; q := p; s.p = q", "v := x; p := new(T); *p = v; q := p; s.p = q"},
		{"a copy of a pointer to a plain value", "p := &n; q := p; *q = 5; i = *q", "p := new(int); *p = n; q := p; *q = 5; i = *q"},
		{"a pointer in a literal", "v := x; p := &v; s.s = &S{p: p}", "v := x; p := new(T); *p = v; s.s = &S{p: p}"},
		{"a pointer in an append", "p := &n; s.ps = append(s.ps, p)", "p := new(int); *p = n; s.ps = append(s.ps, p)"},
		// The pointer is a name of the place (alias.go).
		{"only a name", "v := x; p := &v; p.n++; i = p.n", ""},
		{"only a name, declared", "v := x; var p *T = &v; p.n++; i = p.n", ""},
		{"only a name, assigned", "v := x; var p *T; p = &v; p.n++; i = p.n", ""},
		{"only a name in a call", "p := &n; i = arg(p)", ""},
		{"a copy that is a name", "v := x; p := &v; q := p; q.n++; i = q.n", ""},
		{"declare", "var p *T = &x; r = p", "xNew := new(T); *xNew = x; var p *T = xNew; r = p"},
		{"another package", "s.t = &w", "wNew := new(time.Time); *wNew = w; s.t = wNew"},
		{"literal", "s.s = &S{q: &n, s: &S{p: &x}}", "nNew := new(int); *nNew = n; xNew := new(T); *xNew = x; s.s = &S{q: nNew, s: &S{p: xNew}}"},
		{"slice literal", "s.ps = []*int{&n}", "nNew := new(int); *nNew = n; s.ps = []*int{nNew}"},
		{"map literal", "s.m = map[string]*int{\"a\": &n}", "nNew := new(int); *nNew = n; s.m = map[string]*int{\"a\": nNew}"},
		{"append", "s.ps = append(s.ps, &n)", "nNew := new(int); *nNew = n; s.ps = append(s.ps, nNew)"},
		{"block", "if n > 0 { s.q = &n }", "if n > 0 { nNew := new(int); *nNew = n; s.q = nNew }"},
		{"case", "switch { case n > 0: s.q = &n }", "switch { case n > 0: nNew := new(int); *nNew = n; s.q = nNew }"},
		{"loop", "for range 3 { v := n; s.q = &v }", "for range 3 { v := n; vNew := new(int); *vNew = v; s.q = vNew }"},
		{"generic", "v := G[int]{n}; p := &v; q := []*G[int]{p}; i = q[0].a", "v := G[int]{n}; p := new(G[int]); *p = v; q := []*G[int]{p}; i = q[0].a"},
		{"name in use", "nNew := 1; s.q = &n; i = nNew", "nNew := 1; nNew2 := new(int); *nNew2 = n; s.q = nNew2; i = nNew"},
		{"a value receiver", "i = x.Val(); s.p = &x", "i = x.Val(); xNew := new(T); *xNew = x; s.p = xNew"},
		{"a method behind a pointer", "x.pin.Ptr(); s.p = &x", "x.pin.Ptr(); xNew := new(T); *xNew = x; s.p = xNew"},
		{"an address behind a pointer", "q := &x.pin.m; s.p = &x; *q = 2", "q := &x.pin.m; xNew := new(T); *xNew = x; s.p = xNew; *q = 2"},
		{"a function around it", "f := func(a int) { a++; s.q = &a }; f(1)", "f := func(a int) { a++; aNew := new(int); *aNew = a; s.q = aNew }; f(1)"},
		// The variable has a use after the statement, or in it.
		{"read after", "s.q = &n; i = n", ""},
		{"write after", "s.q = &n; n = 2", ""},
		{"two times", "s.ps = []*int{&n, &n}", ""},
		{"a read in the statement", "s.q, i = &n, n", ""},
		{"a write in the statement", "s.q, n = &n, 2", ""},
		{"after the block", "if i > 0 { s.q = &n }; i = n", ""},
		{"a loop around it", "for range 3 { s.q = &n }", ""},
		{"a use above it in a loop", "for range 3 { i += n; s.q = &n }", ""},
		{"a variable of the loop", "for v := range 3 { s.q = &v }", ""},
		{"a variable of the for", "for v := 0; v < 3; v++ { s.q = &v }", ""},
		{"an outer loop", "v := n; for range 3 { for range 3 { s.q = &v } }", ""},
		{"goto", "again: i += n; s.q = &n; if i < 9 { goto again }", ""},
		{"a result", "s.q = &i", ""},
		// Something else has the variable.
		{"a closure", "f := func() { n++ }; s.q = &n; f()", ""},
		{"in a closure", "f := func() { s.q = &n }; f()", ""},
		{"a deferred closure", "defer func() { i = n }(); s.q = &n", ""},
		{"a result of a closure", "f := func() (a int) { s.q = &a; return }; i = f()", ""},
		{"another address", "q := &n; s.q = &n; *q = 2", ""},
		{"the address of a field", "q := &x.n; s.p = &x; *q = 2", ""},
		{"the address of an element", "q := &x.arr[1]; s.p = &x; *q = 2", ""},
		{"a slice of an array", "q := x.arr[:]; s.p = &x; q[0] = 2", ""},
		{"a method", "q := x.Ptr(); s.p = &x; q.n = 2", ""},
		{"a method of a field", "q := x.in.Ptr(); s.p = &x; q.m = 2", ""},
		{"a method value", "f := x.Ptr; s.p = &x; f().n = 2", ""},
		{"a slice of a slice of an array", "q := x.arr[:][1:]; s.p = &x; q[0] = 2", ""},
		{"the address of an element of an array of arrays", "type Arr [2][2]int; var v Arr; q := &v[1][0]; p := []*Arr{&v}; *q = len(p)", ""},
		// Go does not permit a copy of the value.
		{"a lock", "var v Lock; v.mu.Lock(); s.l = &v; s.l.mu.Unlock()", ""},
		{"an unused lock", "var v Lock; s.l = &v; s.l.mu.Lock()", ""},
		{"a builder", "var v strings.Builder; s.b = &v; i = s.b.Len()", ""},
		// Other places.
		{"an argument", "i = arg(&n)", ""},
		{"a field", "s.q = &x.n", ""},
		{"a package variable", "s.q = &global", ""},
		{"an if", "if p := &n; i > 0 { s.q = p }", ""},
		{"new is another name", "new := 1; i = new; s.q = &n", ""},
		{"the type is another name", "type T = int; s.p = &x", ""},
	} {
		src := head + "\t" + strings.ReplaceAll(c.body, "; ", "\n") + "\n\treturn\n}\n\nvar global int\nvar _ strings.Builder\n\nfunc arg(p *int) int { return *p }\n"
		fset := token.NewFileSet()
		f, err := parser.ParseFile(fset, "p.go", src, 0)
		if err != nil {
			t.Fatalf("%s: %v", c.name, err)
		}
		info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{}, Scopes: map[ast.Node]*types.Scope{}, Implicits: map[ast.Node]types.Object{}}
		pkg, err := (&types.Config{Importer: importer.Default()}).Check("p", fset, []*ast.File{f}, info)
		if err != nil {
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
		undo := lowerLastAddress(pkg, info, []*ast.File{f})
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
		again := &types.Info{}
		if _, err := (&types.Config{Importer: importer.Default()}).Check("p", fset, []*ast.File{f}, again); err != nil {
			t.Errorf("%s: %v", c.name, err)
		}
		if undo(); body() != old {
			t.Errorf("%s: undo gives %s", c.name, body())
		}
	}
}

// TestLastAddressOther checks that a function that a concurrent program can run, and a
// trusted function, keep their addresses.
func TestLastAddressOther(t *testing.T) {
	const src = `package p

type S struct{ q *int }

//lean:system
func Run() { use(&S{}) }

func use(s *S) { n := 1; s.q = &n }

//lean:trusted
func Trusted(s *S, n int) { s.q = &n }

func Plain(s *S, n int) { s.q = &n }
`
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{}, Scopes: map[ast.Node]*types.Scope{}}
	pkg, err := (&types.Config{}).Check("p", fset, []*ast.File{f}, info)
	if err != nil {
		t.Fatal(err)
	}
	if lowerLastAddress(pkg, info, []*ast.File{f}) == nil {
		t.Fatal("nothing changed")
	}
	for _, d := range f.Decls {
		fd, ok := d.(*ast.FuncDecl)
		if !ok {
			continue
		}
		n := map[string]int{"Run": 1, "use": 2, "Trusted": 1, "Plain": 3}[fd.Name.Name]
		if got := len(fd.Body.List); got != n {
			t.Errorf("%s has %d statements, want %d", fd.Name.Name, got, n)
		}
	}
}
