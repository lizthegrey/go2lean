package translate

import (
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestImporterNodes has a package with a node in a variable that changes, and another package of
// the module that gives it a node. It tells if the node can share memory with other code, which
// can then give the same memory to F (issue #1532).
func TestImporterNodes(t *testing.T) {
	const k = `package k

//lean:heap
type Node struct {
	B    []byte
	M    map[int]int
	N    int
	Next *Node
}

var top *Node

SETfunc Set(p *Node) { top = p }

//lean:ensures true
func Top() *Node { return top }

//lean:may_panic
//lean:ensures true
func bump() {
	if top != nil && len(top.B) > 0 {
		top.B[0] = 1
	}
}

//lean:requires len(b) == 1
//lean:may_panic
//lean:ensures r == 0
func F(b []byte) (r byte) {
	b[0] = 0
	bump()
	return b[0]
}
`
	const plain = "package k\n\n//lean:heap\ntype Node struct {\n\tN int\n\tS string\n}\n\nvar top *Node\n\nfunc Set(p *Node) { top = p }\n\n//lean:ensures true\nfunc Has() bool { return top != nil }\n\n//lean:ensures true\nfunc Top() *Node { return top }\n\n//lean:requires q != nil\n//lean:may_panic\n//lean:ensures r\nfunc G(q *int) (r bool) { x := top.N; *q++; return x == top.N }\n"
	const nostate = "package k\n\n//lean:heap\ntype Node struct {\n\tB []byte\n\tN int\n}\n\n//lean:requires p != nil\n//lean:ensures true\nfunc Num(p *Node) int { return p.N }\n"
	const generic = "package k\n\n//lean:heap\ntype Node[T any] struct {\n\tB []byte\n\tV T\n}\n\nvar top *Node[int]\n\n//lean:ensures true\nfunc Set(p *Node[int]) { top = p }\n\n//lean:ensures true\nfunc Has() bool { return top != nil }\n"
	for _, tc := range []struct {
		k, app string
		bad    bool
	}{
		{k, "func H(b []byte) { k.Set(&k.Node{B: b}) }", true},
		{generic, "func H(b []byte) { k.Set(&k.Node[int]{B: b}) }", true},
		{generic, "func H(b []byte) { k.Set(mk[int](b)) }\n\nfunc mk[T any](b []byte) *k.Node[T] { return &k.Node[T]{B: b} }", true},
		{generic, "func H(b []byte) { k.Set(&k.Node[int]{B: slices.Clone(b)}) }", false},
		{k, "func H(b []byte) { p := &k.Node{}; p.B = b; k.Set(p) }", true},
		{k, "func H(b []byte) { k.Top().B = b }", true},
		{k, "func H(b []byte) { *k.Top() = k.Node{B: b} }", true},
		{k, "func H(b []byte) { p := new(k.Node); p.B = b[:1]; k.Set(p) }", true},
		{k, "func H() []byte { b := make([]byte, 1); k.Set(&k.Node{B: b}); return b }", true},
		{k, "func H() byte { b := make([]byte, 1); k.Set(&k.Node{B: b}); return k.F(b) }", true},
		{k, "func H() []byte { return k.Top().B }", true},
		{k, "func H() byte { return k.F(k.Top().B) }", true},
		{k, "func H() *int { return &k.Top().N }", true},
		{k, "func H(m map[int]int) { k.Set(&k.Node{M: m}) }", true},
		{k, "func H(b []byte) { k.Set(mk(b)) }\n\nfunc mk(b []byte) *k.Node { return &k.Node{B: b} }", true},
		{k, "var H = func(b []byte) { k.Set(&k.Node{B: b}) }", true},
		{k, "func init() { k.Set(&k.Node{B: buf}) }\n\nvar buf = make([]byte, 1)\n\nfunc Buf() []byte { return buf }", true},
		{k, "func H(b []byte) { f := k.Set; f(&k.Node{B: b}) }", true},
		{k, "func H(b []byte) { ps := []*k.Node{{B: b}}; k.Set(ps[0]) }", true},
		{k, "func H(b []byte) { type N k.Node; p := &N{B: b}; k.Set((*k.Node)(p)) }", true},
		{k, "func H(b []byte) { reflect.ValueOf(k.Top()).Elem().Field(0).SetBytes(b) }", true},
		{k, "func H(b []byte) { b2 := &k.Top().B; *b2 = b }", true},
		{k, "type T struct{ p *k.Node }\n\nfunc (t T) Put(b []byte) { t.p.B = b }", true},

		{k, "func H(b []byte) { k.Set(&k.Node{B: slices.Clone(b)}) }", false},
		{k, "func H() { k.Set(&k.Node{B: make([]byte, 1), M: map[int]int{}}) }", false},
		{k, "func H() { k.Set(&k.Node{N: 1, Next: k.Top()}) }", false},
		{k, "func H() int { return len(k.Top().B) }", false},
		{k, "func H() { k.Top().B[0] = 1 }", false},
		{k, "func H(b []byte) byte { return k.F(b) }", false},
		{k, "type T struct{ B []byte }\n\nfunc H(b []byte) *T { k.Set(nil); return &T{B: b} }", false},
		{k, "func H() { f := k.Set; f(&k.Node{B: make([]byte, 1)}) }", false},
		{plain, "func H() bool { return k.G(&k.Top().N) }", true},
		{plain, "func H() { p := k.Top(); q := &p.N; k.G(q) }", true},
		{k, "//lean:heap\ntype M struct{ B []byte }\n\nvar m *M\n\nfunc H(b []byte) { println(k.F(slices.Clone(b))); m = &M{B: b} }", false},
		{plain, "func H(n int, s string) { k.Set(&k.Node{N: n, S: s}) }", false},
		{nostate, "func H(b []byte) int { return k.Num(&k.Node{B: b}) }", false},
	} {
		for _, contract := range []string{"", "//lean:ensures true\n"} {
			src := "package app\n\nimport \"m/k\"\n\n"
			if strings.Contains(tc.app, "slices.") {
				src += "import \"slices\"\n\n"
			}
			if strings.Contains(tc.app, "reflect.") {
				src += "import \"reflect\"\n\n"
			}
			files := map[string]string{"go.mod": "module m\n\ngo 1.24\n", "k/k.go": strings.ReplaceAll(tc.k, "SET", contract), "app/a.go": src + tc.app + "\n"}
			_, err := Dir(filepath.Join(writeFiles(t, files), "k"), Options{})
			if tc.bad != (err != nil && strings.Contains(err.Error(), "issue #1532")) || !tc.bad && err != nil {
				t.Errorf("%s (Set with %q)\n\terror = %v, want an error: %v", tc.app, contract, err, tc.bad)
			}
		}
	}
}

// TestImporterNodesBelow checks a package that uses the state of the package with the node, which
// a third one gives a node.
func TestImporterNodesBelow(t *testing.T) {
	const k = "package k\n\n//lean:heap\ntype Node struct {\n\tB []byte\n\tN int\n}\n\nvar top *Node\n\n//lean:ensures true\nfunc Set(p *Node) { top = p }\n\n//lean:may_panic\n//lean:ensures true\nfunc Bump() {\n\tif top != nil && len(top.B) > 0 {\n\t\ttop.B[0] = 1\n\t}\n}\n"
	const use = "package use\n\nimport \"m/k\"\n\n//lean:requires len(b) == 1\n//lean:may_panic\n//lean:ensures r == 0\nfunc F(b []byte) (r byte) {\n\tb[0] = 0\n\tk.Bump()\n\treturn b[0]\n}\n"
	for arg, bad := range map[string]bool{"b": true, "nil": false} {
		app := "package app\n\nimport \"m/k\"\n\nfunc H(b []byte) { k.Set(&k.Node{B: " + arg + "}) }\n"
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "k/k.go": k, "use/u.go": use, "app/a.go": app})
		_, err := Dir(filepath.Join(dir, "use"), Options{})
		if bad != (err != nil) {
			t.Errorf("B: %s: error = %v, want an error: %v", arg, err, bad)
		}
		t.Log(err)
	}
}

// TestImporterTexts has a package with a string in a variable that changes, and another package of
// the module that gives it a string. It tells if unsafe can have made that string of a slice.
func TestImporterTexts(t *testing.T) {
	const k = "package k\n\nvar last string\n\n//lean:ensures true\nfunc Set(s string) { last = s }\n\n//lean:ensures true\nfunc Len() int { return len(last) }\n\n//lean:ensures true\nfunc Num(n int) int { return n }\n"
	const mid = "package mid\n\nimport \"m/k\"\n\nfunc Put(s string) { k.Set(s) }\n"
	const conv = "package conv\n\nimport \"unsafe\"\n\nfunc B2s(b []byte) string { return unsafe.String(&b[0], len(b)) }\n"
	for _, tc := range []struct {
		app string
		bad bool
	}{
		{"func H(b []byte) { k.Set(unsafe.String(&b[0], len(b))) }", true},
		{"func H(b []byte) { k.Set(*(*string)(unsafe.Pointer(&b))) }", true},
		{"func H(b []byte) { k.Set(b2s(b)) }\n\nfunc b2s(b []byte) string { return unsafe.String(&b[0], len(b)) }", true},
		{"func H(b []byte) { put(unsafe.String(&b[0], len(b))) }\n\nfunc put(s string) { k.Set(s) }", true},
		{"func H(b []byte) { mid.Put(unsafe.String(&b[0], len(b))) }", true},
		{"func H(b []byte) { k.Set(conv.B2s(b)) }", true},
		{"func H(b []byte) { f := k.Set; f(unsafe.String(&b[0], len(b))) }", true},

		{"func H(b []byte) { k.Set(string(b)) }", false},
		{"func H(b []byte) { println(unsafe.String(&b[0], len(b))); k.Set(string(b)) }", false},
		{"func H(b []byte) { println(conv.B2s(b)); k.Set(string(b)) }", false},
		{"func H(b []byte) string { println(k.Num(1)); return unsafe.String(&b[0], len(b)) }", false},
		{"type T struct{ s string }\n\nfunc (t *T) Put(b []byte) { println(k.Num(1)); t.s = unsafe.String(&b[0], len(b)) }", false},
	} {
		src := "package app\n\n"
		for _, imp := range []string{"unsafe", "m/k", "m/mid", "m/conv"} {
			if strings.Contains(tc.app, imp[strings.LastIndex(imp, "/")+1:]+".") {
				src += "import \"" + imp + "\"\n\n"
			}
		}
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "k/k.go": k, "mid/m.go": mid, "conv/c.go": conv, "app/a.go": src + tc.app + "\n"})
		_, err := Dir(filepath.Join(dir, "k"), Options{})
		if tc.bad != (err != nil && strings.Contains(err.Error(), "issue #1532")) || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error: %v", tc.app, err, tc.bad)
		}
	}
}

// TestImporterEnds has an importer with a trusted function that gives memory to the library. The
// look at it translates the checked package again, for its methods, and that one must not look at
// the importer again: it had no end.
func TestImporterEnds(t *testing.T) {
	const text = "package k\n\nvar last string\n\n//lean:ensures true\nfunc Set(s string) { last = s }\n\n//lean:ensures true\nfunc Len() int { return len(last) }\n"
	const node = "package k\n\n//lean:heap\ntype Node struct {\n\tB []byte\n\tN int\n}\n\nvar top *Node\n\n//lean:ensures true\nfunc Set(p *Node) { top = p }\n\n//lean:ensures true\nfunc Has() bool { return top != nil }\n"
	const read = "//lean:trusted\nfunc read(r io.Reader, b []byte) { io.ReadFull(r, b) }\n"
	for _, tc := range []struct {
		k, app string
		bad    bool
	}{
		{text, "import (\n\t\"io\"\n\n\t\"m/k\"\n)\n\nfunc H(b []byte) { k.Set(string(b)) }\n\n", false},
		{text, "import (\n\t\"io\"\n\t\"unsafe\"\n\n\t\"m/k\"\n)\n\nfunc H(b []byte) { k.Set(unsafe.String(&b[0], len(b))) }\n\n", true},
		{node, "import (\n\t\"io\"\n\n\t\"m/k\"\n)\n\nfunc H() { k.Set(&k.Node{N: 1}) }\n\n", false},
		{node, "import (\n\t\"io\"\n\n\t\"m/k\"\n)\n\nfunc H(b []byte) { k.Set(&k.Node{B: b}) }\n\n", true},
	} {
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "k/k.go": tc.k, "app/a.go": "package app\n\n" + tc.app + read,
			"top/t.go": "package top\n\nimport (\n\t\"io\"\n\n\t\"m/app\"\n)\n\nvar _ = app.H\n\n" + read})
		_, err := Dir(filepath.Join(dir, "k"), Options{})
		if tc.bad != (err != nil && strings.Contains(err.Error(), "issue #1532")) || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error: %v", tc.app, err, tc.bad)
		}
	}
}

// TestImporterEndsBelow has an importer app of a package h that gives a reader memory and imports the
// checked package k, and with no unsafe and no trusted function. The analysis of h for app translates
// k again, and that one must not look at the importers either.
func TestImporterEndsBelow(t *testing.T) {
	const text = "package k\n\nvar name = \"x\"\n\n//lean:ensures true\nfunc SetName(s string) { name = s }\n\n//lean:ensures true\nfunc Name() string { return name }\n"
	for _, body := range []string{"r.Read(b)", "io.ReadFull(r, b)", "bufio.NewReader(r).Read(b)"} {
		dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "k/k.go": text,
			"h/h.go":   "package h\n\nimport (\n\t\"bufio\"\n\t\"io\"\n\n\t\"m/k\"\n)\n\nvar X = k.Name\n\nvar _ = bufio.NewReader\n\nfunc Do(r io.Reader, b []byte) { " + body + " }\n\nfunc Nop() {}\n",
			"app/a.go": "package app\n\nimport \"m/h\"\n\nfunc T() { h.Nop() }\n"})
		if _, err := Dir(filepath.Join(dir, "k"), Options{}); err != nil {
			t.Errorf("%s: %v", body, err)
		}
	}
}

// TestImporterTextMakers has an importer app that imports neither unsafe nor reflect, and that gets
// the string, or what it needs to make one, from a package below it. go2lean does not read an importer
// that can get neither.
func TestImporterTextMakers(t *testing.T) {
	const k = "//lean:ensures true\nfunc SetS(s string) { last = s }\n\nvar last = \"z\"\n\n//lean:ensures true\nfunc Len() int { return len(last) }\n\n"
	const imp = "package k\n\nimport \"unsafe\"\n\n"
	const b2s = "func B2s(b []byte) string { return unsafe.String(&b[0], len(b)) }\n"
	const asm = "func Str(b []byte) string\n"
	const size = "func Size(b []byte) int\n"
	for _, tc := range []struct {
		name, k, d, app string
		bad             bool
	}{
		{"k gives the string", imp + k + b2s, "", "k.SetS(k.B2s(b))", true},
		{"k gives a pointer", imp + k + "func Ptr(b *[]byte) unsafe.Pointer { return unsafe.Pointer(b) }\n", "", "k.SetS(*(*string)(k.Ptr(&b)))", true},
		{"k gives a pointer in a method", imp + k + "type T struct{}\n\nfunc (T) Ptr(b *[]byte) unsafe.Pointer { return unsafe.Pointer(b) }\n", "", "k.SetS(*(*string)(k.T{}.Ptr(&b)))", true},
		{"a package below k gives the string", "package k\n\nimport \"m/d\"\n\nvar _ = d.N\n\n" + k, "package d\n\nimport \"unsafe\"\n\nconst N = 1\n\n" + b2s, "k.SetS(d.B2s(b))", true},
		{"another package gives the string", "package k\n\n" + k, "package d\n\nimport \"unsafe\"\n\n" + b2s, "k.SetS(d.B2s(b))", true},
		{"assembly in k", "package k\n\n" + k + asm, "", "k.SetS(k.Str(b))", true},
		{"assembly in another package", "package k\n\n" + k, "package d\n\n" + asm, "k.SetS(d.Str(b))", true},
		{"assembly in another package that gives a number", "package k\n\n" + k, "package d\n\n" + size, "k.SetS(string(b[:d.Size(b)]))", false},
		{"assembly in the importer", "package k\n\n" + k, "", "k.SetS(str(b)) }\n\nfunc str(b []byte) string\n\nfunc U() {", true},
		{"k uses unsafe alone", imp + k + "func size(b []byte) int { return int(unsafe.Sizeof(b)) }\n", "", "k.SetS(string(b))", false},
	} {
		files := map[string]string{"go.mod": "module m\n\ngo 1.24\n", "k/k.go": tc.k}
		imports := "import \"m/k\"\n"
		if tc.d != "" {
			files["d/d.go"] = tc.d
			imports = "import (\n\t\"m/d\"\n\t\"m/k\"\n)\n"
		}
		for dir, src := range map[string]string{"k": tc.k, "d": tc.d, "app": tc.app} {
			if strings.Contains(src, asm) || strings.Contains(src, size) || strings.Contains(src, "func str(b []byte) string\n") {
				files[dir+"/a.s"] = "// Go accepts a function with no body in a package with an assembly file.\n"
			}
		}
		files["app/a.go"] = "package app\n\n" + imports + "\nfunc T(b []byte) { " + tc.app + " }\n"
		_, err := Dir(filepath.Join(writeFiles(t, files), "k"), Options{})
		if tc.bad != (err != nil && strings.Contains(err.Error(), "issue #1532")) || !tc.bad && err != nil {
			t.Errorf("%s: error = %v, want an error: %v", tc.name, err, tc.bad)
		}
	}
}

// TestInitCodeUses has a variable that only its initial value sets. The names that initCode makes are
// no uses of it, so it stays a constant.
func TestInitCodeUses(t *testing.T) {
	src := "package k\n\nimport \"regexp\"\n\nvar re = regexp.MustCompile(`a`)\n\n//lean:ensures true\nfunc M(s string) bool { return re.MatchString(s) }\n"
	if _, err := Sources(map[string][]byte{"k.go": []byte(src)}, Options{}); err != nil {
		t.Error(err)
	}
}

// indirectNode and indirectText are packages with a variable that changes, for TestIndirect.
const indirectNode = "package k\n\n//lean:heap\ntype Node struct {\n\tB    []byte\n\tN    int\n\tNext *Node\n}\n\nvar top *Node\n\n//lean:ensures true\nfunc Set(p *Node) { top = p }\n\n//lean:ensures true\nfunc Top() *Node { return top }\n\n//lean:requires len(b) > 0\n//lean:may_panic\n//lean:ensures r == 1\nfunc F(b []byte) (r byte) {\n\tb[0] = 1\n\tif top != nil && len(top.B) > 0 {\n\t\ttop.B[0] = 2\n\t}\n\treturn b[0]\n}\n"
const indirectText = "package k\n\nvar last = \"z\"\n\n//lean:ensures true\nfunc SetS(s string) { last = s }\n\n//lean:requires len(b) == 1 && b[0] == 5\n//lean:may_panic\n//lean:ensures r\nfunc F(b []byte) (r bool) {\n\tif len(last) != 1 || last[0] != 5 {\n\t\treturn true\n\t}\n\tb[0] = 6\n\treturn last[0] == 5\n}\n"

// TestIndirect has code that gives a node or a string shared memory on a route that does not go
// through a body that names the node: an initial value, a helper that gets the node in a T or an
// any, and a method that the package runs through an interface (issues #1532 and #1752). The code is
// in the package app, which imports k, with helpers in h, or in k itself.
func TestIndirect(t *testing.T) {
	const (
		node  = indirectNode
		text  = indirectText
		iface = text + "\ntype G interface{ Get() string }\n\n//lean:may_panic\nfunc Each(g G) { SetS(g.Get()) }\n"
		errs  = text + "\n//lean:may_panic\nfunc Each(g error) { SetS(g.Error()) }\n"
	)
	for _, tc := range []struct {
		name, k, app, h string
		bad             bool
	}{
		{"initial value: node var", node, "var b = []byte{0, 0}\nvar n = &k.Node{B: b}\n\nfunc T() byte { k.Set(n); return k.F(b) }", "", true},
		{"initial value: value var", node, "var b = []byte{0, 0}\nvar n = k.Node{B: b}\n\nfunc T() byte { k.Set(&n); return k.F(b) }", "", true},
		{"initial value: slice lit", node, "var b = []byte{0, 0}\nvar n = []*k.Node{{B: b}}\n\nfunc T() byte { k.Set(n[0]); return k.F(b) }", "", true},
		{"initial value: map lit", node, "var b = []byte{0, 0}\nvar n = map[int]*k.Node{1: {B: b}}\n\nfunc T() byte { k.Set(n[1]); return k.F(b) }", "", true},
		{"initial value: b = n.B", node, "var n = &k.Node{B: []byte{0}}\nvar b = n.B\n\nfunc T() byte { k.Set(n); return k.F(b) }", "", true},
		{"initial value: x = set()", node, "var b = []byte{0, 0}\nvar x = set(&k.Node{B: b})\n\nfunc set(p *k.Node) int { k.Set(p); return 1 }\n\nfunc T() byte { return k.F(b) }", "", true},
		{"initial value: _ = set()", node, "var b = []byte{0, 0}\nvar _ = set(&k.Node{B: b})\n\nfunc set(p *k.Node) int { k.Set(p); return 1 }\n\nfunc T() byte { return k.F(b) }", "", true},
		{"initial value: in h", node, "func T() byte { return k.F(h.Buf) }", "var Buf = []byte{0, 0}\nvar n = &k.Node{B: Buf}\n\nfunc init() { k.Set(n) }", true},
		{"initial value: addr", node, "var n = &k.Node{}\nvar p = &n.N\n\nfunc T() { k.Set(n) }", "", true},
		{"initial value: string", text, "var b = []byte{5}\nvar s = unsafe.String(&b[0], 1)\n\nfunc T() bool { k.SetS(s); return k.F(b) }", "", true},
		{"initial value: string conv", text, "var b = []byte{5}\nvar s = *(*string)(unsafe.Pointer(&b))\n\nfunc T() bool { k.SetS(s); return k.F(b) }", "", true},
		{"initial value: string in h", text, "func T() bool { k.SetS(h.S); return k.F(h.B) }", "var B = []byte{5}\nvar S = unsafe.String(&B[0], 1)\n\nvar _ = k.F", true},
		{"initial value: string in h, no import", text, "func T() bool { k.SetS(h.S); return k.F(h.B) }", "var B = []byte{5}\nvar S = unsafe.String(&B[0], 1)", true},
		{"initial value: ok fresh", node, "var n = &k.Node{B: []byte{1}}\n\nfunc T() { k.Set(n) }", "", false},
		{"initial value: ok clone", node, "var b = []byte{1}\nvar n = &k.Node{B: slices.Clone(b)}\n\nfunc T() { k.Set(n) }", "", false},
		{"initial value: ok own", node, "var b = []byte{1}\n\ntype N struct{ B []byte }\n\nvar n = &N{b}\n\nfunc T() { k.Set(nil) }", "", false},
		{"initial value: ok string", text, "var b = []byte{5}\nvar s = string(b)\n\nfunc T() { k.SetS(s) }", "", false},
		{"helper: h.Copy", node, "func T() { n, m := &k.Node{}, &k.Node{B: make([]byte, 2)}; h.Copy(n, m); n.Next = m; k.Set(n) }", "var X = k.Top\n\nfunc Copy[T any](p, q *T) { *p = *q }", true},
		{"helper: own Copy", node, "func T() { n, m := &k.Node{}, &k.Node{B: make([]byte, 2)}; Copy(n, m); n.Next = m; k.Set(n) }\n\nfunc Copy[T any](p, q *T) { *p = *q }", "", true},
		{"helper: h.Dup", node, "func T() { m := &k.Node{B: make([]byte, 2)}; n := h.Dup(m); n.Next = m; k.Set(n) }", "var X = k.Top\n\nfunc Dup[T any](q *T) *T { x := *q; return &x }", true},
		{"helper: own Dup", node, "func T() { m := &k.Node{B: make([]byte, 2)}; n := Dup(m); n.Next = m; k.Set(n) }\n\nfunc Dup[T any](q *T) *T { x := *q; return &x }", "", true},
		{"helper: own Dup ret", node, "func T() { m := &k.Node{B: make([]byte, 2)}; n := Dup(m); n.Next = m; k.Set(&n) }\n\nfunc Dup[T any](q *T) T { return *q }", "", true},
		{"helper: own Copy2", node, "func T() { n := []*k.Node{{}, {B: make([]byte, 2)}}; Copy2(n); k.Set(n[0]) }\n\nfunc Copy2[T any](s []*T) { *s[0] = *s[1] }", "", true},
		{"helper: h.Copy2", node, "func T() { n := []*k.Node{{}, {B: make([]byte, 2)}}; h.Copy2(n); k.Set(n[0]) }", "var X = k.Top\n\nfunc Copy2[T any](s []*T) { *s[0] = *s[1] }", true},
		{"helper: h.CopyAny", node, "func T() { n, m := &k.Node{}, &k.Node{B: make([]byte, 2)}; h.CopyAny(n, m); n.Next = m; k.Set(n) }", "var X = k.Top\n\nfunc CopyAny(p, q any) { reflect.ValueOf(p).Elem().Set(reflect.ValueOf(q).Elem()) }", true},
		{"helper: own CopyAny", node, "func T() { n, m := &k.Node{}, &k.Node{B: make([]byte, 2)}; CopyAny(n, m); n.Next = m; k.Set(n) }\n\nfunc CopyAny(p, q any) { reflect.ValueOf(p).Elem().Set(reflect.ValueOf(q).Elem()) }", "", true},
		{"helper: two steps", node, "func T() { n, m := &k.Node{}, &k.Node{B: make([]byte, 2)}; C2(n, m); n.Next = m; k.Set(n) }\n\nfunc C2[T any](p, q *T) { Copy(p, q) }\n\nfunc Copy[T any](p, q *T) { *p = *q }", "", true},
		{"helper: through any", node, "var xs []any\n\nfunc G() { CopyAny(xs[0], xs[1]) }\n\nfunc T() { n, m := &k.Node{}, &k.Node{B: make([]byte, 2)}; xs = []any{n, m}; G(); n.Next = m; k.Set(n) }\n\nfunc CopyAny(p, q any) { reflect.ValueOf(p).Elem().Set(reflect.ValueOf(q).Elem()) }", "", true},
		{"helper: func value", node, "func T() { n, m := &k.Node{}, &k.Node{B: make([]byte, 2)}; f := Copy[k.Node]; f(n, m); n.Next = m; k.Set(n) }\n\nfunc Copy[T any](p, q *T) { *p = *q }", "", true},
		{"helper: h func value", node, "func T() { n, m := &k.Node{}, &k.Node{B: make([]byte, 2)}; f := h.Copy[k.Node]; f(n, m); n.Next = m; k.Set(n) }", "var X = k.Top\n\nfunc Copy[T any](p, q *T) { *p = *q }", true},
		{"helper: generic type", node, "type P[T any] struct{ p, q *T }\n\nfunc (x P[T]) Do() { *x.p = *x.q }\n\nfunc T() { n, m := &k.Node{}, &k.Node{B: make([]byte, 2)}; P[k.Node]{n, m}.Do(); n.Next = m; k.Set(n) }", "", true},
		{"helper: h generic type", node, "func T() { n, m := &k.Node{}, &k.Node{B: make([]byte, 2)}; h.P[k.Node]{n, m}.Do(); n.Next = m; k.Set(n) }", "var X = k.Top\n\ntype P[T any] struct{ A, B *T }\n\nfunc (x P[T]) Do() { *x.A = *x.B }", true},
		{"helper: h typed global", node, "func T() { n, m := &k.Node{}, &k.Node{B: make([]byte, 2)}; h.A, h.B = n, m; h.Do(); n.Next = m; k.Set(n) }", "var X = k.Top\n\nvar A, B any\n\nfunc Do() { reflect.ValueOf(A).Elem().Set(reflect.ValueOf(B).Elem()) }", true},
		{"helper: h swap ok typed", node, "func T() { k.Set(h.Mk(1)) }", "var X = k.Top\n\nfunc Mk(n int) *k.Node { return &k.Node{N: n} }", false},
		{"helper: h typed bad", node, "func T(b []byte) { k.Set(h.Mk(b)) }", "var X = k.Top\n\nfunc Mk(b []byte) *k.Node { return &k.Node{B: b} }", true},
		{"helper: ok unrelated generic", node, "func Max[T int | float64](a, b T) T { if a > b { return a }; return b }\n\nfunc T() { k.Set(&k.Node{N: Max(1, 2)}) }", "", false},
		{"helper: ok unrelated copy", node, "func Copy[T any](p, q *T) { *p = *q }\n\nfunc T() { k.Set(nil); a, b := 1, 2; Copy(&a, &b) }", "", false},
		{"helper: ok stack of ints", node, "type St[T any] struct{ xs []T }\n\nfunc (s *St[T]) Push(x T) { s.xs = append(s.xs, x) }\n\nfunc T() { k.Set(nil); s := &St[int]{}; s.Push(1) }", "", false},
		{"helper: ok fmt", node, "func T() { k.Set(nil); fmt.Println(\"x\") }", "", false},
		{"method: iface", iface, "type g struct{ b []byte }\n\nfunc (g g) Get() string { return unsafe.String(&g.b[0], 1) }\n\nfunc T() bool { b := []byte{5}; k.Each(g{b}); return k.F(b) }", "", true},
		{"method: iface type of h", iface, "func T() bool { b := []byte{5}; k.Each(h.G{b}); return k.F(b) }", "type G struct{ B []byte }\n\nfunc (g G) Get() string { return unsafe.String(&g.B[0], 1) }", true},
		{"method: iface New of h", iface, "func T() bool { b := []byte{5}; k.Each(h.New(b)); return k.F(b) }", "type g struct{ B []byte }\n\nfunc New(b []byte) interface{ Get() string } { return g{b} }\n\nfunc (g g) Get() string { return unsafe.String(&g.B[0], 1) }", true},
		{"method: error", errs, "type g struct{ b []byte }\n\nfunc (g g) Error() string { return unsafe.String(&g.b[0], 1) }\n\nfunc T() bool { b := []byte{5}; k.Each(g{b}); return k.F(b) }", "", true},
		{"method: struct with iface", text + "\ntype O struct{ G interface{ Get() string } }\n\n//lean:may_panic\nfunc Each(o O) { SetS(o.G.Get()) }\n", "type g struct{ b []byte }\n\nfunc (g g) Get() string { return unsafe.String(&g.b[0], 1) }\n\nfunc T() bool { b := []byte{5}; k.Each(k.O{g{b}}); return k.F(b) }", "", true},
		{"method: generic", text + "\n//lean:may_panic\nfunc Each[G interface{ Get() string }](g G) { SetS(g.Get()) }\n", "type g struct{ b []byte }\n\nfunc (g g) Get() string { return unsafe.String(&g.b[0], 1) }\n\nfunc T() bool { b := []byte{5}; k.Each(g{b}); return k.F(b) }", "", true},
		{"method: ok method only used here", text, "type g struct{ b []byte }\n\nfunc (g g) Get() string { return unsafe.String(&g.b[0], 1) }\n\nfunc T() { println(g{[]byte{1}}.Get()); k.SetS(\"x\") }", "", false},
		{"method: ok safe method", iface, "type g struct{ b []byte }\n\nfunc (g g) Get() string { return string(g.b) }\n\nfunc T() { k.Each(g{[]byte{1}}) }", "", false},
		{"append lit", node, "func T(b []byte) { k.Set(&k.Node{B: append([]byte(nil), b...)}) }", "", false},
		{"helper: generic result of h", node, "func T() { st = k.Node{B: make([]byte, 2)}; p, q := h.Get[k.Node](), h.Get[k.Node](); p.Next = q; k.Set(p) }\n\nvar st any", "var v any\n\nfunc Get[T any]() *T { x := v.(T); return &x }\n\ntype C[T any] struct{ V any }\n\nfunc (c *C[T]) Get() *T { x := c.V.(T); return &x }\n\nfunc New[T any](v any) *C[T] { return &C[T]{v} }", true},
		{"helper: generic result of h through one of app", node, "func T() { st = k.Node{B: make([]byte, 2)}; p, q := get[k.Node](), get[k.Node](); p.Next = q; k.Set(p) }\n\nvar st any\n\nfunc get[T any]() *T { return h.Get[T]() }", "var v any\n\nfunc Get[T any]() *T { x := v.(T); return &x }\n\ntype C[T any] struct{ V any }\n\nfunc (c *C[T]) Get() *T { x := c.V.(T); return &x }\n\nfunc New[T any](v any) *C[T] { return &C[T]{v} }", true},
		{"helper: generic type of h", node, "var c h.C[k.Node]\n\nfunc T() { st = k.Node{B: make([]byte, 2)}; p, q := c.Get(), c.Get(); p.Next = q; k.Set(p) }\n\nvar st any", "var v any\n\nfunc Get[T any]() *T { x := v.(T); return &x }\n\ntype C[T any] struct{ V any }\n\nfunc (c *C[T]) Get() *T { x := c.V.(T); return &x }\n\nfunc New[T any](v any) *C[T] { return &C[T]{v} }", true},
		{"helper: generic function of k", node + "\nvar any1 any\n\nfunc Get[T any]() *T { x := any1.(T); return &x }\n", "func T() { st = k.Node{B: make([]byte, 2)}; p, q := k.Get[k.Node](), k.Get[k.Node](); p.Next = q; k.Set(p) }\n\nvar st any", "", true},
		{"in k: initial value: node", node, "var gb = []byte{0, 0}\nvar gn = &Node{B: gb}\n\nfunc T() byte { Set(gn); return F(gb) }", "", true},
		{"in k: initial value: string", text, "var b = []byte{5}\nvar s = unsafe.String(&b[0], 1)\n\nfunc T() bool { SetS(s); return F(b) }", "", true},
		{"in k: initial value: reachable", node, "var gb = []byte{0, 0}\nvar gn = &Node{B: gb}\n\n//lean:requires len(b) > 0\n//lean:may_panic\n//lean:ensures r == 1\nfunc F2(b []byte) (r byte) { b[0] = 1; if gn != nil && len(gn.B) > 0 { gn.B[0] = 2 }; return b[0] }\n\nfunc T() byte { return F2(gb) }", "", true},
		{"in k: helper: Copy", node, "func T() { n, m := &Node{}, &Node{B: make([]byte, 2)}; Copy(n, m); n.Next = m; Set(n) }\n\nfunc Copy[T any](p, q *T) { *p = *q }", "", true},
		{"in k: helper: Dup", node, "func T() { m := &Node{B: make([]byte, 2)}; n := Dup(m); n.Next = m; Set(n) }\n\nfunc Dup[T any](q *T) *T { x := *q; return &x }", "", true},
		{"in k: i3", iface, "type g struct{ b []byte }\n\nfunc (g g) Get() string { return unsafe.String(&g.b[0], 1) }\n\nfunc T() bool { b := []byte{5}; Each(g{b}); return F(b) }", "", true},
		{"in k: ok", node, "var gn = &Node{B: []byte{1}}\n\nfunc T() { Set(gn) }", "", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			pkg := func(name, src string) string {
				imports := ""
				for _, path := range []string{"fmt", "reflect", "slices", "unsafe", "m/h", "m/k"} {
					if regexp.MustCompile(`\b` + filepath.Base(path) + `\.`).MatchString(src) {
						imports += "import \"" + path + "\"\n"
					}
				}
				return "package " + name + "\n\n" + imports + "\n" + src + "\n"
			}
			files := map[string]string{"go.mod": "module m\n\ngo 1.24\n", "k/k.go": tc.k}
			if strings.HasPrefix(tc.name, "in k: ") {
				files["k/more.go"] = pkg("k", tc.app)
			} else {
				files["app/a.go"] = pkg("app", tc.app)
			}
			if tc.h != "" {
				files["h/h.go"] = pkg("h", tc.h)
			}
			_, err := Dir(filepath.Join(writeFiles(t, files), "k"), Options{})
			if tc.bad != (err != nil) || err != nil && !regexp.MustCompile(`issue #(1532|1434|1535)\)`).MatchString(err.Error()) {
				t.Errorf("error = %v, want an error: %v", err, tc.bad)
			}
		})
	}
}
