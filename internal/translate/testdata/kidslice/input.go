// Package kidslice has structs that contain themselves through a slice: the structure has the
// array of the slice, and a function gives the slice (issue #1566).
package kidslice

type Node struct {
	kids []*Node
	k    int
}

//lean:requires n != nil && len(n.kids) < 1000
//lean:ensures len(n.kids) == old(len(n.kids))+1 && n.k == old(n.k)
func (n *Node) Add(k int) { n.kids = append(n.kids, &Node{k: k}) }

//lean:requires n != nil && 0 <= i && i < len(n.kids) && n.kids[i] != nil
//lean:ensures n.kids[i].k == k && len(n.kids) == old(len(n.kids))
func (n *Node) Set(i, k int) { n.kids[i].k = k }

//lean:ensures len(result.kids) == 2 && result.k == a
func Make(a int) Node { return Node{kids: []*Node{&Node{k: a}, &Node{}}, k: a} }

type Val struct {
	name string
	sub  []Val
}

//lean:requires len(v.sub) > 0
//lean:ensures result == v.sub[0].name
func First(v Val) string { return v.sub[0].name }

// A B-tree node has a pointer to its slice.
type G[K comparable, V any] struct {
	keys []K
	vals []V
	kids *[]*G[K, V]
}

//lean:requires g != nil
//lean:ensures result == (g.kids == nil)
func (g *G[K, V]) Leaf() bool { return g.kids == nil }

//lean:requires g != nil
//lean:ensures g.kids != nil && len(*g.kids) == 0
func (g *G[K, V]) Split() { g.kids = new([]*G[K, V]) }

type edges []edge

type edge struct {
	kids edges
	n    int
}

//lean:ensures result == len(e)
func (e edges) Len() int { return len(e) }

//lean:ensures result == len(e.kids)
func Count(e edge) int { return e.kids.Len() }

// Tree has such a struct in it.
type Tree struct {
	root *Node
	all  []Node
}

//lean:requires t.root != nil
//lean:ensures result == len(t.root.kids)
func (t Tree) Width() int { return len(t.root.kids) }

// The field mk has the name of the constructor of a Lean structure.
type odd struct {
	mk []odd
	n  int
}

//lean:ensures len(result.mk) == 1
func Odd(n int) odd { return odd{mk: []odd{{n: n}}} }

// The struct is before the named slice, and has the name of the slice in a field.
type item struct {
	subs items
	n    int
}

type items []item

//lean:ensures result == len(i.subs)
func (i item) Count() int { return len(i.subs) }

// Flip has a slice of another instance of itself, which the model leaves out.
type Flip[K, V any] struct {
	kids  []Flip[K, V]
	other []Flip[V, K]
	k     K
}

//lean:ensures result == len(ks)
func Flips(ks []Flip[int, string]) int { return len(ks) }

// Through has itself in a type argument of the element. Lean cannot define that, so the model
// leaves the field out.
type Through struct {
	kids []Pair[Through]
	ptrs []*Pair[*Through]
	k    int
}

type Pair[T any] struct{ x T }

//lean:ensures result == t.k
func (t Through) K() int { return t.k }

// The type parameter has the name of the variable that go2lean could use.
type Small[x any] struct {
	kids []Small[x]
	v    x
}

//lean:ensures result == len(s.kids)
func (s Small[x]) Len() int { return len(s.kids) }

// Grow appends a copy of the struct to its own field.
//
//lean:may_panic
func Grow(s string) (int, int) {
	v := Val{name: s, sub: []Val{{name: "b"}, {name: "cc"}}}
	t := v
	v.sub = append(v.sub, t)
	return len(v.sub[2].sub), len(v.sub[2].name)
}

// Element appends an element of the slice to it.
//
//lean:may_panic
func Element(s string) (int, int) {
	v := Val{name: "a", sub: []Val{{name: "b"}, {name: s}}}
	v.sub = append(v.sub, v.sub[1])
	return len(v.sub), len(v.sub[2].name)
}

type twoVals struct {
	v, w Val
}

// Other appends a struct to a field of the one beside it.
//
//lean:may_panic
func Other(s string) int {
	x := twoVals{v: Val{name: s}}
	x.w.sub = append(x.w.sub, x.v)
	return len(x.w.sub[0].name)
}
