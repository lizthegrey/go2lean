// Package harnesstypes has names that the harness uses for types and for the nodes that it
// prints, in a package with a state (issue #868).
package harnesstypes

type String struct{ N int }

type Array struct{ S String }

//lean:heap
type Node struct {
	V    int
	Next *Node
	Kids []*Node
}

var count int

func Inc(s String) Array { count += s.N; return Array{String{count}} }

func Same(p *Node) *Node { return p }

func New(n int) *Node { return &Node{V: n, Next: &Node{V: diffShow_Node(n)}} }

func diffShow_Node(n int) int { return n + 1 }
