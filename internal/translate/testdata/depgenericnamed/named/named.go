// Package named has generic named types that are not structs, which the
// packages use and reject use.
package named

type Mapper[K comparable, V any] map[K]V

func NewMapper[K comparable, V any]() Mapper[K, V] { return make(Mapper[K, V]) }

func (m Mapper[K, V]) Get(key K) V { return m[key] }

func (m Mapper[K, V]) Set(key K, value V) Mapper[K, V] {
	if m != nil {
		m[key] = value
	}
	return m
}

type List[T any] []T

func (l List[T]) Put(i int, x T) { l[i] = x }

type Phantom[T any] []int
