// Package paramstore has functions that put a parameter in another parameter
// (issue #1620). The function only reads the one that it stores, and no caller
// writes one name and reads the other after it.
package paramstore

type Node struct {
	v    int
	next *Node
}

type List struct {
	head  *Node
	nodes []*Node
	items []int
	index map[string]int
}

func (l *List) SetHead(n *Node)               { l.head = n }
func (l *List) Add(n *Node)                   { l.nodes = append(l.nodes, n) }
func (l *List) SetItems(items []int)          { l.items = items }
func (l *List) SetIndex(index map[string]int) { l.index = index }
func (l *List) SetNext(n *Node)               { l.head = n.next }

// Wrap puts the parameter in a new node.
func (l *List) Wrap(n *Node) { l.head = &Node{v: 1, next: n} }

// Through calls a function that stores.
func Through(l *List, items []int) { l.SetItems(items) }

// ReadBoth reads both names.
func ReadBoth() int {
	l, items := &List{}, []int{1}
	l.SetItems(items)
	return l.items[0] + items[0]
}

// WriteOne writes one name, and does not read the other again.
func WriteOne() int {
	l, n := &List{}, &Node{v: 1}
	x := n.v
	l.Add(n)
	l.nodes[0].v = 7
	return l.nodes[0].v + x
}

type Bytes struct{ s []int }

type Slot struct{ x any }

// SetAny puts the parameter in an any (issue #1708).
func (l *Slot) SetAny(s []int) { l.x = Bytes{s} }

// ReadAny reads both names.
func ReadAny() int {
	l, s := &Slot{}, []int{1}
	l.SetAny(s)
	b, ok := l.x.(Bytes)
	if !ok || len(b.s) == 0 {
		return 0
	}
	return b.s[0] + s[0]
}
