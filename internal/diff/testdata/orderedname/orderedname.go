// Package orderedname compares constraints with the types of cmp.Ordered under other names (issue
// #1566), with Go (TestOrderedName).
package orderedname

type ordered interface {
	~int | ~int8 | ~int16 | ~int32 | ~int64 |
		~uint | ~uint8 | ~uint16 | ~uint32 | ~uint64 | ~uintptr |
		~float32 | ~float64 | ~string
}

type signed interface {
	~int | ~int8 | ~int16 | ~int32 | ~int64
}

type unsigned interface {
	~uint | ~uint8 | ~uint16 | ~uint32 | ~uint64 | ~uintptr
}

// parts has the types in the unions of other constraints, as x/exp/constraints has.
type parts interface {
	signed | unsigned | ~float32 | ~float64 | ~string
}

type embeds interface{ ordered }

func Less[T ordered](a, b T) bool { return a < b }

func Max[T parts](a, b T) T {
	if a >= b {
		return a
	}
	return b
}

func Same[T ordered](a, b T) bool { return a == b && !Less(a, b) }

func Least[T embeds](a, b T) T {
	if Less(b, a) {
		return b
	}
	return a
}

//lean:heap
type node[K ordered, V any] struct {
	key   K
	value V
	next  *node[K, V]
}

func find[K ordered, V any](n *node[K, V], k K) (v V, ok bool) {
	//lean:decreases length(n)
	for ; n != nil; n = n.next {
		if !(n.key < k) && !(k < n.key) {
			return n.value, true
		}
	}
	return v, false
}

func insert[K ordered, V any](n *node[K, V], k K, v V) *node[K, V] {
	return &node[K, V]{key: k, value: v, next: n}
}

type Name string

func Use(a, b int, s, u string, x uint8) (bool, int, string, bool, Name, uint8) {
	return Less(a, b), Max(a, b), Max(s, u), Same(a, b), Least(Name(s), Name(u)), Least(x, 7)
}

func Map(a, b int, s, u string) (int, bool, string, bool) {
	var n *node[int, string]
	n = insert(n, a, s)
	n = insert(n, b, u)
	v, ok := find(n, a)
	var m *node[string, int]
	m = insert(m, s, a)
	m = insert(m, u, b)
	w, found := find(m, s)
	return w, found, v, ok
}
