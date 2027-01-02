// Package graph has nodes that hold the edges to other nodes in a slice, for go2lean
// issue #90. The nodes are in the heap of marked types (//lean:heap), so two edges can
// go to one node, and an edge can go back.
package graph

// Edge goes to a node.
type Edge struct {
	Label byte
	To    *Node
}

// Node is a node of the graph.
//
//lean:heap
type Node struct {
	Val   int
	edges []Edge
	owner *Graph
}

// Graph is a graph with a root. It and its nodes point to each other.
//
//lean:heap
type Graph struct {
	root *Node
	n    int
}

// last tells if the last edge of n goes to m: a definition for contracts.
//
//lean:def ((Heap.at! h n).edges.data[(Heap.at! h n).edges.data.size - 1]!).To = m
func (n *Node) last(m *Node) bool {
	return n.edges[len(n.edges)-1].To == m
}

// Add adds an edge to m.
//
//lean:requires n != nil && len(n.edges) < 1000
//lean:ensures len(n.edges) == old(len(n.edges)) + 1
//lean:ensures n.last(m)
//lean:ensures n.Val == old(n.Val)
func (n *Node) Add(label byte, m *Node) {
	n.edges = append(n.edges, Edge{label, m})
}

// New makes a graph with one node.
//
//lean:ensures result != nil && result.n == 1
//lean:ensures result.root != nil && result.root.owner == result
func New() *Graph {
	g := &Graph{n: 1}
	g.root = &Node{owner: g}
	return g
}

// SetVal writes a node, and reads it through another name.
//
//lean:requires n != nil && m != nil
//lean:ensures result == n.Val
//lean:ensures n == m ==> result == v
func SetVal(n, m *Node, v int) int {
	m.Val = v
	return n.Val
}
