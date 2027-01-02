// Package treelength has recursion and loops down trees and lists, with length(p) as the measure
// (issue #1566). Each function makes its tree from numbers. A wrong measure would show as a
// result that the model does not know.
package treelength

type T struct {
	l, r *T
	k    int
}

//lean:requires t != nil
//lean:decreases length(t)
func insert(t *T, k int) {
	if k < t.k {
		if t.l == nil {
			t.l = &T{k: k}
			return
		}
		insert(t.l, k)
		return
	}
	if t.r == nil {
		t.r = &T{k: k}
		return
	}
	insert(t.r, k)
}

//lean:decreases length(t)
func height(t *T) int {
	if t == nil {
		return 0
	}
	return 1 + max(height(t.l), height(t.r))
}

// hash goes through the tree in order.
//
//lean:decreases length(t)
func hash(t *T, h int) int {
	if t == nil {
		return h*3 + 1
	}
	return hash(t.r, hash(t.l, h)*7+t.k)
}

//lean:decreases length(t)
func mirror(t *T) *T {
	if t == nil {
		return nil
	}
	return &T{l: mirror(t.r), r: mirror(t.l), k: t.k}
}

func Tree(xs []int8) (int, int, int) {
	t := &T{k: 10}
	for _, x := range xs {
		insert(t, int(x))
	}
	return height(t), hash(t, 0), hash(mirror(t), 0)
}

func Find(xs []int8, k int8) int {
	t := &T{k: 10}
	for _, x := range xs {
		insert(t, int(x))
	}
	n := 0
	//lean:decreases length(t)
	for t != nil && t.k != int(k) {
		n++
		if int(k) < t.k {
			t = t.l
		} else {
			t = t.r
		}
	}
	return n
}

type list[V any] struct {
	next *list[V]
	v    V
}

//lean:decreases length(l)
func last[V any](l *list[V], d V) V {
	if l == nil {
		return d
	}
	return last(l.next, l.v)
}

func List(xs []string) string {
	var l *list[string]
	for _, x := range xs {
		l = &list[string]{l, x}
	}
	return last(l, "none")
}
