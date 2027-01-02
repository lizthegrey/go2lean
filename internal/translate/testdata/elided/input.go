// Package elided has literals of pointers with the type left out (issue #1566).
package elided

type T struct {
	next *T
	kids []*T
	k    int
}

//lean:heap
type H struct {
	next *H
	v    int
}

type list []*T

type gen[K any] struct{ v K }

func Slice(a int8) (int, int) {
	xs := []*T{{k: int(a)}, {k: 2, next: &T{k: 3}}, nil, {}}
	xs[0].k++
	return xs[0].k + xs[1].next.k, len(xs)
}

func Tree(a int8) int {
	t := &T{kids: []*T{{k: int(a)}, {kids: []*T{{k: 5}, {nil, nil, 6}}}}}
	t.kids[1].kids[0].k += t.kids[0].k
	return t.kids[1].kids[0].k*10 + t.kids[1].kids[1].k
}

func Array(a int8) (int, bool) {
	xs := [3]*T{2: {k: int(a)}}
	return xs[2].k, xs[0] == nil
}

func Named(a int8) int {
	l := list{{k: 1}, {k: int(a)}}
	return l[1].k + len(l)
}

func Nested(a int8) int {
	xs := [][]*T{{{k: 1}}, {{k: int(a)}, {k: 3}}}
	return xs[1][0].k + xs[1][1].k
}

func Generic(a int8) int {
	xs := []*gen[int]{{v: int(a)}, {2}}
	return xs[0].v + xs[1].v
}

// Nodes has two names for one node of the heap.
func Nodes(a int8) int {
	xs := []*H{{v: int(a)}, {v: 2}}
	xs[0].next = xs[1]
	xs[1].v = 7
	return xs[0].next.v + xs[0].v
}

func Map(a int8) int {
	m := map[string]*H{"a": {v: int(a)}, "b": {}}
	m["a"].v++
	n := m["a"]
	n.v += 10
	return m["a"].v + m["b"].v
}

var table = []*T{{k: 4}, {k: 8}}

func Table(i uint8) int { return table[i%2].k }
