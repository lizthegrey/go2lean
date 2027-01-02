// Package heapgenericargs calls functions of a generic //lean:heap type with explicit type
// arguments (#1720).
package heapgenericargs

//lean:heap
type entry[K comparable, V any] struct {
	key  K
	val  V
	next *entry[K, V]
}

func one[K comparable, V any](k K, v V) *entry[K, V] { return &entry[K, V]{key: k, val: v} }

func size[K comparable, V any](e *entry[K, V]) (n int) {
	//lean:decreases length(e)
	for ; e != nil; e = e.next {
		n++
	}
	return n
}

// The two instances are one type in Lean, and each has a store of its own.
func All(a int, b int64) int {
	return size[int, int64](one[int, int64](a, b)) + size(one[int64, int](b, a))
}

// Only the first argument is explicit.
func First(a int, s string) int { return size[int](one[int](a, s)) }

func Paren(a int) int { return size((one[int, bool])(a, true)) }

func set[K comparable, V any](e *entry[K, V], v V) {
	if e != nil {
		e.val = v
	}
}

// A deferred call uses the store of its instance.
func Defer(e *entry[int, int], f *entry[int, int64]) int {
	defer set(e, 1)
	defer set[int, int64](f, 2)
	return size(e)
}
