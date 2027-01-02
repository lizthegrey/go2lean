package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestCopyMiddle has nodes in the package in, a package mid that has them in a struct and marks no
// type, and a package top that uses mid (issue #1902). Each program with want has to be an error, as
// the model would have a node in two stores, or would not see what Go does.
func TestCopyMiddle(t *testing.T) {
	t.Parallel()
	const in = "package in\n\n//lean:heap\ntype N struct {\n\tV    int\n\tNext *N\n}\n\n//lean:may_panic\nfunc New(v int) *N { return &N{V: v} }\n\n//lean:may_panic\nfunc (n *N) Set(v int) { n.V = v }\n"
	const mid = "package mid\n\nimport \"m/in\"\n\ntype Box struct {\n\tK int\n\tn *in.N\n}\n\nfunc New(v int) *Box { return &Box{n: in.New(v)} }\n\n//lean:requires b != nil\n//lean:may_panic\nfunc (b *Box) Get() int { return b.n.V }\n\n//lean:requires b != nil\n//lean:may_panic\nfunc (b *Box) Put(v int) { b.n.Set(v) }\n\nfunc (b *Box) Node() *in.N { return b.n }\n"
	const use = "//lean:may_panic\nfunc F(a int) int { b := mid.New(a); b.Put(a + 1); return b.Get() }"
	// With a node in it, top needs the copy.
	const direct = "//lean:requires n != nil\n//lean:may_panic\nfunc Direct(n *in.N) int { return n.V }"
	for name, tc := range map[string]struct {
		mid   string            // more code of mid
		top   string            // the code of top, or use
		files map[string]string // more files
		alone bool              // without direct
		want  string
	}{
		"a method":                 {},
		"the node of the box":      {top: "//lean:may_panic\nfunc F(a int) int { b := mid.New(a); n := b.Node(); n.V += 3; b.Put(b.Get() * 2); return n.V }"},
		"the nodes themselves too": {top: "//lean:may_panic\nfunc F(a int) int { b := mid.New(a); n := in.New(4); n.Next = b.Node(); n.Next.V = 9; return b.Get() }"},
		"a field of a struct":      {top: "type T struct{ b *mid.Box }\n\n//lean:may_panic\nfunc F(a int) int { t := T{b: mid.New(a)}; return t.b.Get() }"},
		"a struct with a lock":     {top: "type T struct {\n\tmu sync.Mutex\n\tb  *mid.Box\n}\n\n//lean:requires t != nil && t.b != nil\n//lean:may_panic\nfunc (t *T) Get() int { t.mu.Lock(); defer t.mu.Unlock(); return t.b.Get() }"},
		"a function type":          {mid: "type Call func(v int)\n\n//lean:may_panic\nfunc Each(b *Box, c Call) int { return b.Get() }", top: "//lean:may_panic\nfunc F(a int) int { return mid.Each(mid.New(a), nil) }"},
		"a second package in the middle": {top: "//lean:may_panic\nfunc F(a int) int { o := far.New(a); return o.Get() }",
			files: map[string]string{"far/far.go": "package far\n\nimport \"m/mid\"\n\ntype Out struct{ b *mid.Box }\n\nfunc New(v int) *Out { return &Out{mid.New(v)} }\n\n//lean:requires o != nil && o.b != nil\n//lean:may_panic\nfunc (o *Out) Get() int { return o.b.Get() }\n"}},
		"another package that has no nodes": {top: "//lean:may_panic\nfunc F(a int) int { b := mid.New(far.One(a)); return b.Get() }",
			files: map[string]string{"far/far.go": "package far\n\nfunc One(v int) int { return v + 1 }\n"}},

		"a generic function":            {mid: "//lean:may_panic\nfunc Gen[T any](b *Box, v T) T { b.n.Set(4); return v }", top: "//lean:may_panic\nfunc F(a int) int { b := mid.New(a); return mid.Gen(b, a) + b.Get() }", alone: true},
		"a named slice of nodes":        {mid: "type List []*in.N", want: "its type List has the node N in it"},
		"a conversion of a node in mid": {mid: "type plain struct {\n\tV    int\n\tNext *in.N\n}\n\nfunc (b *Box) P() *plain { return (*plain)(b.n) }", want: "converts a pointer to a node"},
		"a variable of mid":             {mid: "var last *Box\n\nfunc Keep(b *Box) { last = b }", want: "the package-level variable last can have a node in it"},
		"a variable of mid with a node": {mid: "var last *in.N", want: "the package-level variable last can have a node in it"},
		"a variable of top":             {top: "var last []*mid.Box\n\n" + use, want: "the package-level variable last can have a node in it"},
		"a count in mid":                {mid: "var count int\n\nfunc (b *Box) Inc() { count++ }", want: "the function Inc uses count"},
		"a function with no node":       {mid: "func two(v int) int { return v * 2 }\n\nfunc (b *Box) Two() int { return two(b.K) }", want: "the function Two uses the function two, which has no node"},
		"another type":                  {mid: "type Opt struct{ A int }\n\nfunc (b *Box) Opt() Opt { return Opt{b.K} }", want: "the function Opt uses the type Opt, which is not //lean:heap"},
		"a function type with a method": {mid: "type Call func(v int)\n\nfunc (c Call) Do() {}\n\nfunc (b *Box) Each(c Call) {}", want: "the function Each uses the type Call"},
		"a named slice of boxes":        {mid: "type List []*Box", want: "its type List has the node Box in it"},
		"a box that is an error":        {mid: "func (b *Box) Error() string { return \"\" }", want: "the node Box has an Error method"},
		"a trusted function in mid":     {mid: "//lean:trusted\n//lean:ensures true\nfunc (b *Box) Put2(v int) { b.n.V = v }", want: "it has a //lean:trusted"},
		"a trusted function in top":     {top: "//lean:trusted\n//lean:ensures true\nfunc t(b *mid.Box) { b.Put(9) }\n\n" + use, want: "each have a copy of the //lean:heap nodes of m/in"},
		"a conversion of a box":         {top: "type plain struct {\n\tK int\n\tn *in.N\n}\n\n//lean:may_panic\nfunc F(a int) int { b := mid.New(a); var x any = any(*b); _ = x; return b.Get() }", want: "converts a pointer to a node"},
		"an embedded box":               {top: "type T struct{ *mid.Box }\n\n//lean:may_panic\nfunc F(a int) int { return T{mid.New(a)}.Get() }", want: "a struct embeds the node Box"},
		"a box in an any":               {top: "//lean:may_panic\nfunc F(a int) bool { var x any = mid.New(a); _, ok := x.(*mid.Box); return ok }", want: "as an any"},
		"a box in an interface of mid":  {mid: "type Getter interface{ Get() int }\n\n//lean:requires g != nil\n//lean:may_panic\nfunc Call(g Getter) int { return g.Get() }", top: "//lean:may_panic\nfunc F(a int) int { return mid.Call(mid.New(a)) }", want: "as the interface mid.Getter of another package"},
		"a box that another package gives": {top: "//lean:may_panic\nfunc F(a int) int { b := far.Make(a); return b.Get() + mid.New(1).Get() }",
			files: map[string]string{"far/far.go": "package far\n\nimport \"m/mid\"\n\nfunc Make(v int) *mid.Box { return mid.New(v) }\n"}, want: "two copies of the //lean:heap nodes"},
		"a package with a copy that runs": {top: "//lean:may_panic\nfunc F(a int) int { return far.Run(a) + mid.New(1).Get() }",
			files: map[string]string{"far/far.go": "package far\n\nimport \"m/mid\"\n\n//lean:may_panic\nfunc Run(v int) int { b := mid.New(v); b.Put(3); return b.Get() }\n"}, want: "two copies of the //lean:heap nodes"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			top := tc.top
			if top == "" {
				top = use
			}
			if !tc.alone {
				top += "\n\n" + direct
			}
			src := "package top\n\n"
			for _, path := range []string{"m/far", "m/in", "m/mid", "sync"} {
				if strings.Contains(strings.ReplaceAll(" "+top, "main.", ""), path[strings.LastIndex(path, "/")+1:]+".") {
					src += "import \"" + path + "\"\n\n"
				}
			}
			files := map[string]string{"go.mod": "module m\n\ngo 1.24\n", "in/in.go": in, "mid/mid.go": mid + "\n" + tc.mid + "\n", "top/top.go": src + top + "\n"}
			for name, text := range tc.files {
				files[name] = text
			}
			_, err := Dir(filepath.Join(writeFiles(t, files), "top"), Options{})
			if tc.want == "" && err != nil || tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want)) {
				t.Errorf("error = %v, want %q", err, tc.want)
			}
		})
	}
}

// TestCopyMiddleNotNeeded: a package gets no copy of its own for a struct of a package in the middle
// that is not generic, so the contracts that are proved in the package stay. With a generic struct
// there, both packages get one.
func TestCopyMiddleNotNeeded(t *testing.T) {
	t.Parallel()
	const in = "package in\n\n//lean:heap\ntype N struct{ V int }\n"
	for name, tc := range map[string]struct {
		mid, box, want, not string
		direct              string
	}{
		"a struct of the middle":         {mid: "type Box struct{ n *in.N }", box: "mid.Box", want: "far.C.Hits", not: "far_C.Hits"},
		"a generic struct of the middle": {mid: "type Box[T any] struct {\n\tn *in.N\n\tt T\n}", box: "mid.Box[int]", want: "far_C.Hits", not: "far.C.Hits"},
		"the node itself":                {mid: "type Box struct{ n *in.N }", box: "mid.Box", want: "far_C.Hits", not: "far.C.Hits", direct: "\n//lean:requires n != nil\n//lean:ensures result == n.V\nfunc G(n *in.N) int { return n.V }\n"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			imp := ""
			if tc.direct != "" {
				imp = "\t\"m/in\"\n"
			}
			res, err := Dir(filepath.Join(writeFiles(t, map[string]string{
				"go.mod":     "module m\n\ngo 1.24\n",
				"in/in.go":   in,
				"mid/mid.go": "package mid\n\nimport \"m/in\"\n\n" + tc.mid + "\n",
				"far/far.go": "package far\n\nimport \"m/mid\"\n\ntype C struct {\n\tB *" + tc.box + "\n\th int\n}\n\n//lean:requires c != nil\n//lean:ensures result == c.h\nfunc (c *C) Hits() int { return c.h }\n",
				"top/top.go": "package top\n\nimport (\n\t\"m/far\"\n" + imp + "\t\"m/mid\"\n)\n\n//lean:requires c != nil && b != nil\n//lean:ensures result == 0\nfunc F(c *far.C, b *" + tc.box + ") int { return c.Hits() - c.Hits() }\n" + tc.direct,
			}), "top"), Options{})
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(res.Gen, tc.want) || strings.Contains(res.Gen, tc.not) {
				t.Errorf("the model must call %s and not %s:\n%s", tc.want, tc.not, res.Gen)
			}
		})
	}
}
