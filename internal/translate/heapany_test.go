package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestHeapAnyDep checks what a package with an any in a //lean:heap node, its own or one of
// a package that it imports, can do with an any of another package (#1566).
func TestHeapAnyDep(t *testing.T) {
	const (
		node = `
//lean:heap
type node struct{ v any }
`
		gives = "can give an any to its caller"
		holds = "it can hold memory, and the //lean:heap node "
	)
	for _, c := range []struct{ name, imports, code, want string }{
		{"gets", `"m/box"`, node + "func F(n *node, k int) int { return box.Cmp(k, n.v) }", ""},
		{"plain", `"m/box"`, node + "func F(n *node, k int) int { n.v = k; return box.Add(k, 1) }", ""},
		{"result", `"m/box"`, node + "func F(n *node, s box.S) { n.v = box.Box(s) }", "Box of package m/box " + gives},
		{"field of a result", `"m/box"`, node + "func F(n *node, s box.S) { n.v = box.Hold(s).V }", "Hold of package m/box " + gives},
		{"pointer", `"m/box"`, node + "func F(n *node, s box.S) { b := &box.B{}; box.Fill(b, s); n.v = b.V }", "Fill of package m/box " + gives},
		{"variable", `"m/box"`, node + "func F(n *node) { n.v = box.V }", "V of package m/box " + gives},
		{"type of the other package", `"m/box"`, node + "func F(n *node, s box.S) { n.v = s }", holds + "p.node"},
		// The node is in a package that p imports.
		{"node of an import", `"m/lst"`, "type S struct{ xs []int }\nfunc F(s S) any { return s }\nfunc G(k int) int { return lst.One(k) }", holds + "lst.node"},
		{"node of an import of an import", `"m/mid"`, "type S struct{ xs []int }\nfunc F(s S) any { return s }\nfunc G(k int) int { return mid.Two(k) }", holds + "lst.node"},
		{"no node", `"m/box"`, "type S struct{ xs []int }\nfunc F(s S) any { return s }\nfunc G(k int) int { return box.Add(k, 1) }", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			dir := writeFiles(t, map[string]string{
				"go.mod": "module m\n\ngo 1.24\n",
				"box/b.go": `package box

type S struct{ XS []int }
type B struct{ V any }

var V any = 1

func Box(s S) any            { return s }
func Hold(s S) B             { return B{s} }
func Fill(b *B, s S)         { b.V = s }
func Add(a, b int) int       { return a + b }
func Cmp(a, b any) int {
	x, _ := a.(int)
	y, _ := b.(int)
	return x - y
}
`,
				"lst/l.go": "package lst\n" + node + "func One(k int) int { n := &node{v: k}; x, _ := n.v.(int); return x }\n",
				"mid/m.go": "package mid\n\nimport \"m/lst\"\n\nfunc Two(k int) int { return lst.One(k) }\n",
				"p/p.go":   "package p\n\nimport " + c.imports + "\n" + c.code + "\n",
			})
			_, err := Dir(filepath.Join(dir, "p"), Options{})
			switch {
			case c.want == "" && err != nil:
				t.Errorf("unexpected error: %v", err)
			case c.want != "" && (err == nil || !strings.Contains(err.Error(), c.want)):
				t.Errorf("no error with %q: %v", c.want, err)
			}
		})
	}
}

// TestHeapAnyVar has a package-level variable that reaches a node with an any in it. Code that
// is left out of the model can put memory in the any, which a verified function then writes
// through its parameter.
func TestHeapAnyVar(t *testing.T) {
	const bad = "that can reach a //lean:heap node with an any in it: "
	for _, c := range []struct{ name, code, want string }{
		{"literal", "type node struct{ v any }\nvar head *node\n\n//lean:ensures true\nfunc Init() { head = &node{} }\nfunc Set(b []int) { println(); head.v = S{b} }", bad + "head"},
		{"literal in an array", "type node struct{ v any }\nvar head *node\n\n//lean:ensures true\nfunc Init() { head = &node{} }\nfunc Set(b []int) { println(); head.v = [1]S{{b}} }", bad + "head"},
		{"slice of any", "type node struct{ v []any }\nvar head *node\n\n//lean:ensures true\nfunc Init() { head = &node{} }\nfunc Set(b []int) { println(); head.v = []any{S{b}} }", bad + "head"},
		{"new node", "type node struct{ v any }\nvar head *node\n\n//lean:ensures true\nfunc Init() { head = nil }\nfunc Set(b []int) { println(); head = &node{v: S{b}} }", bad + "head"},
		{"list", "type node struct{ v any }\ntype list struct{ head *node }\nvar l list\n\n//lean:ensures true\nfunc Init() { l = list{} }\nfunc Set(b []int) { println(); l.head = &node{v: S{b}} }", bad + "l"},
		{"node behind a node", "type node struct{ next *item }\n\n//lean:heap\ntype item struct{ v any }\nvar head *node\n\n//lean:ensures true\nfunc Init() { head = &node{} }\nfunc Set(b []int) { println(); head.next = &item{v: S{b}} }", bad + "head"},
		// No node with an any comes from a variable.
		{"no any", "type node struct{ v int }\nvar head *node\n\n//lean:ensures true\nfunc Init() { head = &node{} }", ""},
		{"parameter", "type node struct{ v any }\nvar n int\n\n//lean:requires p != nil\n//lean:ensures true\nfunc Set(p *node) { p.v = 1; n++ }", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			dir := writeFiles(t, map[string]string{
				"go.mod": "module m\n\ngo 1.24\n",
				"p/p.go": "package p\n\ntype S struct{ Xs []int }\n\n//lean:heap\n" + c.code + "\n",
			})
			_, err := Dir(filepath.Join(dir, "p"), Options{})
			switch {
			case c.want == "" && err != nil:
				t.Errorf("unexpected error: %v", err)
			case c.want != "" && (err == nil || !strings.Contains(err.Error(), c.want)):
				t.Errorf("no error with %q: %v", c.want, err)
			}
		})
	}
}
