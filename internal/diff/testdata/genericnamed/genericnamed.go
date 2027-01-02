// Package genericnamed calls the methods of generic named types that are not
// structs: TestGenericNamed compares the model with Go.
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

func (m Mapper[K, V]) OK(key K) (V, bool) {
	v, ok := m[key]
	return v, ok
}

func (m Mapper[K, V]) Set(key K, value V) Mapper[K, V] {
	if m != nil {
		m[key] = value
	}
	return m
}

func (m Mapper[K, V]) MustSet(key K, value V) { m[key] = value }

func (m Mapper[K, V]) Delete(key K) { delete(m, key) }

func (m Mapper[_, _]) Len() int { return len(m) }

func (m Mapper[K, V]) Clone() Mapper[K, V] {
	r := NewMapper[K, V]()
	for k, v := range m {
		r[k] = v
	}
	return r
}

type List[T any] []T

func (l List[T]) size() int { return len(l) }

func (l List[T]) At(i int) T { return l[i] }

func (l List[T]) Put(i int, x T) { l[i] = x }

func (l *List[T]) Push(x T) { *l = append(*l, x) }

type Sorted[T cmp.Ordered] []T

func (s Sorted[T]) Min() T {
	var m T
	for i, x := range s {
		if i == 0 || x < m {
			m = x
		}
	}
	return m
}

type Table[T any] map[string]List[T]

func (t Table[T]) At(k string, i int) T { return t[k].At(i) }

type Pred[T any] func(T) bool

func (p Pred[T]) Test(x T) bool { return p(x) }

type Key struct {
	A int
	B string
}

type Conf struct {
	Widths Mapper[int, int]
	Names  List[string]
}

//lean:ensures true
func Get(c Conf, k, i int) (int, string) { return c.Widths.Get(k), c.Names.At(i) }

//lean:ensures true
func OK(m Mapper[string, bool], k string) (bool, bool) { return m.OK(k) }

//lean:ensures true
func SetDelete(k, v, j int) (int, bool, int) {
	m := NewMapper[int, int]()
	m.Set(k, v)
	r, ok := m.OK(j)
	m.Delete(j)
	return r, ok, m.Len()
}

// MustSet of a nil map panics.
//
//lean:ensures true
func NilSet(ok bool, k string) int {
	var m Mapper[string, int]
	if ok {
		m = Mapper[string, int]{"a": 1}
	}
	m.Set(k, 2)
	m.MustSet(k, 3)
	return m.Len()
}

//lean:ensures true
func StructKey(a, b int, s, u string) int {
	m := Mapper[Key, int]{}
	m.Set(Key{a, s}, 1)
	m.Set(Key{b, u}, 2)
	return m.Get(Key{a, s})*10 + m.Len()
}

//lean:ensures true
func Conv(m map[string]int, k string) (int, int) {
	return Mapper[string, int](m).Get(k), Mapper[string, int](nil).Len()
}

//lean:ensures true
func Clone(m Mapper[int, int], k int) (int, int) {
	c := m.Clone()
	return c.Get(k), c.Len()
}

//lean:ensures true
func Put(i int, x string) string {
	c := Conf{Names: List[string]{"a", "b"}}
	c.Names.Put(i, x)
	return c.Names[0]
}

//lean:ensures true
func Push(x int) (int, int) {
	l := new(List[int])
	l.Push(x)
	l.Push(1)
	return l.size(), (*l)[0]
}

//lean:ensures true
func Min(xs []int, ss []string) (int, string) { return Sorted[int](xs).Min(), Sorted[string](ss).Min() }

//lean:ensures true
func TableAt(a, b, i int) int { return Table[int]{"x": {a, b}}.At("x", i) }

//lean:ensures true
func Test(x, y int) bool {
	p := Pred[int](func(n int) bool { return n < y })
	return p.Test(x)
}
