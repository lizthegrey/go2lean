// Package heapslicereject has uses of a slice of a //lean:heap node that give its memory a
// second name (issue #1566).
package heapslicereject

//lean:heap
type Node struct {
	S    []int
	Kids []*Node
}

// Other gives a part of the slice to another node.
//
//lean:ensures true
func Other(n, m *Node) { m.S = n.S[:1] }

//lean:ensures true
func Field(n *Node) *Node { return &Node{S: n.S[1:]} }

//lean:ensures true
func Var(n *Node) int {
	a := n.S[1:]
	n.S[1] = 2
	return a[0]
}

// Append can write the memory of n.S.
//
//lean:ensures true
func Append(n, m *Node) { m.S = append(n.S, 1) }

//lean:ensures true
func AppendPart(n *Node) []int { return append(n.S[:1], 2) }

// Cap has a limit for the capacity, which the model does not have.
//
//lean:ensures true
func Cap(n *Node) { n.S = n.S[:1:1] }

func next(n *Node) int {
	n.S = append(n.S, 1)
	return 0
}

// Call changes the slice while copy has the old one.
//
//lean:ensures true
func Call(n *Node, xs []int) { copy(n.S[next(n):], xs) }

func get(n *Node) *Node { return n }

//lean:ensures true
func Path(n *Node, xs []int) { copy(get(n).S, xs) }

// Longer can read elements that the model forgot.
//
//lean:trusted
//lean:ensures true
func Longer(n *Node) int {
	n.S = n.S[:cap(n.S)]
	return n.S[len(n.S)-1]
}

// Hidden copies elements after the length, which the model does not have.
//
//lean:trusted
//lean:ensures true
func Hidden(n *Node) int {
	xs := append([]int(nil), n.S[:cap(n.S)]...)
	return xs[len(xs)-1]
}

//lean:ensures true
func Elem(n *Node) int {
	r := 0
	for _, x := range n.S {
		copy(n.S[1:], n.S)
		r += x
	}
	return r
}
