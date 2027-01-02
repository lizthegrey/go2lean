// Package recursionheap has recursive functions on //lean:heap nodes and on package
// variables that change: TestRecursionHeap compares the model with Go.
package recursionheap

//lean:heap
type Node struct {
	Val, Height int
	L, R        *Node
}

//lean:heap
type Item struct {
	Val  int
	Next *Item
}

//lean:heap
type tree[T comparable] struct {
	v    T
	n    int
	kids []*tree[T]
}

func height(p *Node) int {
	if p == nil {
		return 0
	}
	return p.Height
}

// insert writes the nodes on the way back.
//
//lean:decreases d
func insert(p *Node, v, d int) *Node {
	if p == nil || d <= 0 {
		return &Node{Val: v, Height: 1}
	}
	if v < p.Val {
		p.L = insert(p.L, v, d-1)
	} else {
		p.R = insert(p.R, v, d-1)
	}
	p.Height = 1 + max(height(p.L), height(p.R))
	return p
}

// find has a measure that reads the heap.
//
//lean:decreases p.Height
func (p *Node) find(v int) (*Node, bool) {
	if p == nil {
		return nil, false
	}
	if p.Val == v {
		return p, true
	}
	if v < p.Val {
		return p.L.find(v)
	}
	return p.R.find(v)
}

// walk gives a value that depends on the order of the calls.
//
//lean:decreases p.Height
func walk(p *Node, acc int) int {
	if p == nil {
		return acc
	}
	acc = walk(p.L, acc)
	return walk(p.R, 7*acc+p.Val)
}

// Tree makes a tree, and reads it.
func Tree(a, b, c, d, v int) (int, int, bool, int, int) {
	var root *Node
	root = insert(root, a, 10)
	root = insert(root, b, 10)
	root = insert(root, c, 10)
	root = insert(root, d, 10)
	n, ok := root.find(v % 4)
	m, _ := root.find(c)
	h := 0
	if n != nil {
		h = n.Height
	}
	return root.Height, h, ok, walk(root, 1), m.Height
}

// Double writes each item, and the measure is the length of the list.
//
//lean:decreases length(p)
func Double(p *Item) int {
	if p == nil {
		return 0
	}
	p.Val *= 2
	n := Double(p.Next)
	return n + p.Val
}

// Cut writes the pointer that the measure follows.
//
//lean:decreases length(p)
func Cut(p *Item, v int) *Item {
	if p == nil {
		return nil
	}
	if p.Val == v {
		return Cut(p.Next, v)
	}
	p.Next = Cut(p.Next, v)
	return p
}

// Cycle ends in Go by the count, and the length of a cycle does not get smaller.
func Cycle(d int) int {
	p := &Item{Val: 1}
	p.Next = p
	return round(p, d%5)
}

//lean:decreases length(p)
func round(p *Item, d int) int {
	if d <= 0 {
		return p.Val
	}
	return round(p.Next, d-1)
}

var calls int

//lean:decreases n
func even(n int) bool {
	calls++
	if n <= 0 {
		return true
	}
	return odd(n - 1)
}

//lean:decreases n
func odd(n int) bool {
	calls += 2
	if n <= 0 {
		return false
	}
	return even(n - 1)
}

// Even gives the state too. It starts at 0: after an unknown call the model starts again
// from the first state, and Go does not.
func Even(n int) (bool, int) {
	calls = 0
	r := even(n % 20)
	return r, calls
}

//lean:decreases d
func sum[T comparable](p *tree[T], v T, d int) int {
	if p == nil || d <= 0 {
		return 0
	}
	n := 0
	if p.v == v {
		n = p.n
	}
	for _, k := range p.kids {
		n += sum(k, v, d-1)
		p.n++
	}
	return n
}

// Kids calls the recursive function in a loop, for two types. One node has two parents.
func Kids(a, b int, s string) (int, int, int) {
	leaf := &tree[int]{v: a, n: 1}
	root := &tree[int]{v: b, n: 2, kids: []*tree[int]{leaf, {v: a, n: 3, kids: []*tree[int]{leaf}}, nil}}
	one := &tree[string]{v: s, n: 4, kids: []*tree[string]{{v: "a", n: 5}}}
	return sum(root, a, 5), sum(one, s, 5), root.n
}
