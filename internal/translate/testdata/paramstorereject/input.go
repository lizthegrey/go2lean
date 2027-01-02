// Package paramstorereject has functions that put a parameter in another one,
// where Go and a model with two copies differ (issue #1620).
package paramstorereject

type Node struct {
	v    int
	next *Node
}

type List struct {
	head, tail *Node
	items      []int
	inner      *List
}

func set(l *List, items []int)     { l.items = items }
func setHead(l *List, n *Node)     { l.head = n }
func setInner(l, inner *List)      { l.inner = inner }
func through(l *List, items []int) { set(l, items) }

// Source: the caller writes the parameter that the function stored.
func Source() int {
	l, items := &List{}, []int{1}
	set(l, items)
	items[0] = 7
	return l.items[0]
}

// Stored: the caller writes through the place where it is.
func Stored() int {
	l, n := &List{}, &Node{v: 1}
	setHead(l, n)
	l.head.v = 7
	return n.v
}

func Inner() int {
	l, in := &List{}, &List{}
	setInner(l, in)
	in.items = []int{1}
	return len(l.inner.items)
}

// Deep: two calls down.
func Deep() int {
	l, items := &List{}, []int{1}
	through(l, items)
	items[0] = 7
	return l.items[0]
}

// Two: one parameter in two others.
func Two() int {
	l, m, items := &List{}, &List{}, []int{1}
	set(l, items)
	set(m, items)
	l.items[0] = 7
	return m.items[0]
}

// Writes: the function writes what it stored.
func Writes(l *List, items []int) {
	l.items = items
	l.items[0] = 7
}

// Twice: the caller gets one parameter back with two names in it.
func Twice(l *List, n *Node) {
	l.head = n
	l.tail = n
}

// Both: two parameters that the caller gets back.
func Both(l, m *List, n *Node) {
	l.head = n
	m.head = n
}

// Local: the target is not a parameter. The rule is only for callers.
func Local(l *List, items []int) int {
	var m List
	l.items = nil
	m.items = items
	return len(m.items)
}

type setter interface{ Set(n *Node) }

// Set is no error: it has a pointer receiver, and setter holds no pointer in the model.
func (l *List) Set(n *Node) { l.head = n }

type putter interface{ Put(l *List, n *Node) }

type Put struct{}

// Put: an interface can call it, and its caller does not know the function.
func (p Put) Put(l *List, n *Node) { l.head = n }

// Literal: a function literal has no summary.
var Literal = func(l *List, n *Node) { l.head = n }

type Bytes struct{ s []int }

type Cell struct{ v int }

type Ptr struct{ c *Cell }

type Slot struct{ x any }

func setAny(v []any, s []int)          { v[0] = Bytes{s} }
func setAt(x *any, s []int)            { *x = Bytes{s} }
func setKey(m map[string]any, c *Cell) { m["a"] = Ptr{c} }
func (l *Slot) set(s []int)            { l.x = Bytes{s} }

// InAny: the function puts the memory in an any (issue #1708).
func InAny(v []any, s []int) {
	setAny(v, s)
	s[0] = 7
}

func InAnyAt(s []int) any {
	var x any
	setAt(&x, s)
	s[0] = 7
	return x
}

func InAnyKey(m map[string]any, c *Cell) {
	setKey(m, c)
	c.v = 7
}

func InAnyField(l *Slot, s []int) {
	l.set(s)
	s[0] = 7
}
