// Package named has generic named types that are not structs, which package
// usenamed uses.
package named

// Mapper is a map.
type Mapper[K comparable, V any] map[K]V

// Get gives the value of a key, or the zero value.
//
//lean:ensures true
func (m Mapper[K, V]) Get(key K) V { return m[key] }

// Two tells if the map has more than one key.
//
//lean:ensures true
func (m Mapper[_, V]) Two(v V) bool { return len(m) > 1 }

// List is a slice.
type List[T any] []T

// Put writes an element.
//
//lean:requires 0 <= i && i < len(l)
//lean:ensures len(l) == old(len(l))
func (l List[T]) Put(i int, x T) { l[i] = x }
