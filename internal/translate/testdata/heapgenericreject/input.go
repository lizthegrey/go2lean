// Package heapgenericreject has the uses of a generic //lean:heap type that are errors (#1566).
package heapgenericreject

//lean:heap
type node[T any] struct {
	value T
	next  *node[T]
}

type List[T any] struct{ head *node[T] }

func (l *List[T]) Push(v T) { l.head = &node[T]{value: v, next: l.head} }

func (l List[T]) Top() T { return l.head.value }

//lean:heap
type xOther[T comparable] struct{ n *xOther[T] }

//lean:heap
type xUnion[T int | int8] struct{ n *xUnion[T] }

// The type argument can be struct{}, which has no size.
//
//lean:heap
type xZero[T any] struct{ v T }

//lean:heap
type plain struct{ n int }

type S struct{ xs []int }

var total int

// The caller has the memory too.
func Slice(xs []int) {
	l := &List[[]int]{}
	l.Push(xs)
	xs[0] = 1
}

func Struct(xs []int) {
	l := &List[S]{}
	l.Push(S{xs})
}

type A struct{ ps [2]*int }

func Array(p *int) {
	l := &List[A]{}
	l.Push(A{ps: [2]*int{p, p}})
}

func Pointer(p *int) {
	l := &List[*int]{}
	l.Push(p)
}

func Node(p *plain) {
	l := &List[*plain]{}
	l.Push(p)
}

func Any(x any) {
	l := &List[any]{}
	l.Push(x)
}

func Error(e error) {
	l := &List[error]{}
	l.Push(e)
}

// A function with no type parameters does not know the store.
func Read(l *List[int]) int { return l.head.value }

func Write(l *List[int]) { l.head.value = 1 }

func New() *node[int] { return &node[int]{} }

func NewZero() *node[int] { return new(node[int]) }

func Get(l List[int]) int {
	total++
	return l.Top()
}

// A function with type parameters has only the nodes at these.
func OtherInstance[T any](l *List[T], x T) int {
	l.Push(x)
	m := &List[int]{}
	m.Push(1)
	return m.Top()
}

func OfSlice[T any](x []T) {
	l := &List[[]T]{}
	l.Push(x)
}

func TwoParams[T, U any](l *List[T], m *List[U], x T, y U) {
	l.Push(x)
	m.Push(y)
}

func Constraint[T comparable](l *List[T], x T) { l.Push(x) }

func State[T any](l *List[T], x T) {
	l.Push(x)
	total++
}

func reset() { total = 0 }

func Reset[T any](l *List[T], x T) {
	l.Push(x)
	reset()
}

func Plain[T any](l *List[T], x T, p *plain) {
	l.Push(x)
	p.n++
}

func Value(l *List[int]) {
	f := l.Push
	f(1)
}
