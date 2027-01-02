// Package genericnamedreject has the generic named types, and the uses of
// them, that are errors.
package genericnamedreject

type P struct{ X int }

type Mapper[K comparable, V any] map[K]V

func (m Mapper[K, V]) Get(key K) V { return m[key] }

func (m Mapper[K, V]) Set(key K, value V) Mapper[K, V] {
	m[key] = value
	return m
}

type List[T any] []T

func (l List[T]) Put(i int, x T) { l[i] = x }

func (l List[T]) Tail() List[T] { return l[1:] }

func Zero[T any](l List[T]) T {
	var z T
	return z
}

// Lean cannot find the type argument of a value of these.
type Phantom[T any] []int

type PhantomOf[T any] []Phantom[T]

// The zero value has elements.
type Array[T any] [2]T

type Basic[T any] int

type Union[T uint8 | uint16] []T

type Itself[T any] map[string]Itself[T]

// In Go the write of y is seen through x.
func Shared() int {
	x := Mapper[string, int]{}
	y := x.Set("a", 1)
	y.Set("b", 2)
	return x.Get("b")
}

func SharedTail() int {
	x := List[int]{1, 2, 3}
	y := x.Tail()
	y.Put(0, 9)
	return x[1]
}

// The generic code gives [] for the zero value of [2]int.
func ArrayArg(m map[string][2]int) int { return Mapper[string, [2]int](m).Get("a")[1] }

func ArrayElem(l [][2]int) int { return Zero(List[[2]int](l))[1] }

// A NaN is not equal to itself.
func FloatKey(k float64) int { return Mapper[float64, int]{k: 1}.Get(k) }

type FloatStruct struct{ F float64 }

func FloatStructKey(k FloatStruct) int { return Mapper[FloatStruct, int]{k: 1}.Get(k) }

// Go compares the addresses.
func PointerKey(m Mapper[*P, int], p *P) int { return m.Get(p) }

func AnyKey(m Mapper[any, int]) int { return m.Get(1) }

// The elements share memory.
func PointerElem(m Mapper[string, *P]) int { return len(m) }

func AsAny(l List[int]) any { return l }

type Sizer interface{ Size() int }

func (l List[T]) Size() int { return len(l) }

func AsInterface(l List[int]) Sizer { return l }

// A deferred call has the same rules (issue #1575).
func (l List[T]) NoZero(eq func(a, b T) bool) {
	var z T
	for _, x := range l {
		if eq(x, z) {
			panic("zero")
		}
	}
}

// In Go this panics: the element is the zero value of [2]int.
func Deferred(eq func(a, b [2]int) bool) { defer List[[2]int]([][2]int{{0, 0}}).NoZero(eq) }
