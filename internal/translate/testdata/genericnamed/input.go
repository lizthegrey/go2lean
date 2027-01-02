// Package genericnamed has generic named types that are not structs, and their
// methods.
package genericnamed

import "cmp"

type Mapper[K comparable, V any] map[K]V

func NewMapper[K comparable, V any]() Mapper[K, V] { return make(Mapper[K, V]) }

func (m Mapper[K, V]) Get(key K) V {
	if m == nil {
		var zero V
		return zero
	}
	return m[key]
}

func (m Mapper[K, V]) Set(key K, value V) Mapper[K, V] {
	if m != nil {
		m[key] = value
	}
	return m
}

func (m Mapper[K, V]) Keys() []K {
	keys := make([]K, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	return keys
}

// A receiver with a type parameter that has no name.
func (m Mapper[_, V]) Len() int { return len(m) }

type List[T any] []T

// The name starts with a lower case letter: it has a prime.
func (l List[T]) size() int { return len(l) }

func (l List[T]) Put(i int, x T) { l[i] = x }

func (l *List[T]) Push(x T) { *l = append(*l, x) }

type Sorted[T cmp.Ordered] []T

func (s Sorted[T]) Less(i, j int) bool { return s[i] < s[j] }

type Pred[T any] func(T) bool

func (p Pred[T]) Test(x T) bool { return p(x) }

// A type of another generic named type, and a struct with an instance.
type Table[T any] map[string]List[T]

func (t Table[T]) Count(k string) int { return t[k].size() }

type Box[T any] struct {
	Items List[T]
	Index Mapper[string, T]
}

func (b Box[T]) First() T { return b.Items[0] }

type Conf struct{ Widths Mapper[int, int] }

func Use(c Conf, m map[string]int, k int) (int, int, int) {
	x := NewMapper[int, int]()
	x.Set(k, 1)
	return c.Widths.Get(k) + x.Get(k), Mapper[string, int](m).Len(), Mapper[int, bool](nil).Len()
}

func Lists(i, x int) (int, bool, bool) {
	l := List[int]{1, 2, 3}
	l.Put(i, x)
	p := Pred[int](func(n int) bool { return n > 1 })
	return l.size(), p.Test(l[0]), Sorted[int]{1, x}.Less(0, 1)
}
