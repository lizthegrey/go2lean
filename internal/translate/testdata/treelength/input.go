// Package treelength has length(p) in contracts of structs with one or more pointers to
// themselves, generic ones too: the number of nodes (issue #1566).
package treelength

import "cmp"

type Tree struct {
	l, r *Tree
	k    int
}

// Height goes down both sides.
//
//lean:ensures result >= 0 && (result == 0) == (t == nil)
//lean:requires length(t) < 1000000
//lean:decreases length(t)
func Height(t *Tree) int {
	if t == nil {
		return 0
	}
	a, b := Height(t.l), Height(t.r)
	if a < b && b < 1000000 {
		return b + 1
	}
	if a < 1000000 {
		return a + 1
	}
	return 1
}

//lean:ensures true
func Find(t *Tree, k int) bool {
	//lean:decreases length(t)
	for t != nil {
		if k == t.k {
			return true
		}
		if k < t.k {
			t = t.l
		} else {
			t = t.r
		}
	}
	return false
}

// Insert changes the tree that it goes down.
//
//lean:requires t != nil
//lean:decreases length(t)
func Insert(t *Tree, k int) {
	if k < t.k {
		if t.l == nil {
			t.l = &Tree{k: k}
			return
		}
		Insert(t.l, k)
		return
	}
	if t.r == nil {
		t.r = &Tree{k: k}
		return
	}
	Insert(t.r, k)
}

//lean:ensures t != nil ==> length(t) == length(t.l)+length(t.r)+1
//lean:ensures result ==> length(t) == 1
func Leaf(t *Tree) bool { return t != nil && t.l == nil && t.r == nil }

type Node[K cmp.Ordered, V any] struct {
	l, m, r *Node[K, V]
	key     K
	val     V
	a       [2]int
	tags    map[string]V
}

//lean:decreases length(n)
func (n *Node[K, V]) Get(k K) (V, bool) {
	var zero V
	if n == nil {
		return zero, false
	}
	switch {
	case k < n.key:
		return n.l.Get(k)
	case k > n.key:
		return n.r.Get(k)
	}
	return n.val, true
}

//lean:decreases length(n)
func Walk[K cmp.Ordered, V any](n *Node[K, V], d int) int {
	if n == nil {
		return d
	}
	return Walk(n.r, Walk(n.m, Walk(n.l, d)))
}

type List[T any] struct {
	next *List[T]
	v    T
}

//lean:ensures true
func Last[T any](l *List[T], d T) T {
	//lean:decreases length(l)
	for l != nil {
		d = l.v
		l = l.next
	}
	return d
}

// chainLength has a prime in the model, as go2lean makes a definition with this name.
func (t *Tree) chainLength() int { return 1 }

func (l *List[T]) chainLength() int { return 2 }

// Other has pointers to other instances of itself, which the model leaves out, and a slice of
// itself. The length follows only next.
type Other[K, V any] struct {
	a    *Other[V, K]
	b    *Other[int, string]
	next *Other[K, V]
	kids []Other[K, V]
	k    K
}

// Swapped has no length, as its only pointer is to another instance.
type Swapped[K, V any] struct {
	o *Swapped[V, K]
	k K
}

// n has the name of a variable that go2lean could use in the definition.
type n struct{ l, r *n }

//lean:decreases length(t)
func count(t *n) int {
	if t == nil {
		return 0
	}
	return count(t.l)&1 + count(t.r)&1
}

// Count calls it.
//
//lean:ensures true
func Count(t *n) int { return count(t) }

// Field has a field with the name of the definition, so it has no length.
type Field struct{ chainLength, r *Field }

//lean:ensures result == (f == nil)
func Nil(f *Field) bool { return f == nil }
