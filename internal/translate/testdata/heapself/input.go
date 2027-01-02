// Package heapself has //lean:heap types that reach themselves in a slice of structs
// and through another marked type (issue #90).
package heapself

type edge struct {
	label byte
	node  *node
}

//lean:heap
type node struct {
	val   int
	edges []edge
}

//lean:requires n != nil && len(n.edges) < 1000
//lean:ensures len(n.edges) == old(len(n.edges)) + 1
//lean:ensures n.val == old(n.val)
func (n *node) addEdge(e edge) { n.edges = append(n.edges, e) }

//lean:heap
type A struct {
	n int
	b *B
}

//lean:heap
type B struct {
	n int
	a *A
}

//lean:requires a != nil
//lean:ensures result == a.n
func back(a *A) int {
	a.b = &B{a: a}
	a.b.a.n = 4
	return a.n
}

//lean:heap
type tree struct {
	n    int
	kids []*tree
}

// first reads a node through the slice of another one.
//
//lean:requires t != nil && len(t.kids) > 0 && t.kids[0] != nil
func first(t *tree) int { return t.kids[0].n }

// add makes a node.
func add(t *tree, n int) { t.kids = append(t.kids, &tree{n: n}) }
