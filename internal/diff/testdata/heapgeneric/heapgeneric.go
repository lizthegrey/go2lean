// Package heapgeneric has generic //lean:heap types: TestHeapGeneric compares the model with
// Go. The functions with no type parameters make lists and trees of more than one type.
package heapgeneric

//lean:heap
type node[T comparable] struct {
	value T
	prev  *node[T]
	next  *node[T]
}

// List is a doubly linked list.
type List[T comparable] struct {
	head *node[T]
	tail *node[T]
	size int
}

//lean:heap
type tree[T comparable] struct {
	value T
	key   int
	kids  []*tree[T]
	first *node[T]
}

//lean:heap
type counter struct{ n int }

type Point struct{ X, Y int }

var total int

func (l *List[T]) PushBack(v T) {
	n := &node[T]{value: v, prev: l.tail}
	if l.tail == nil {
		l.head = n
	} else {
		l.tail.next = n
	}
	l.tail = n
	l.size++
}

func (l *List[T]) PushFront(v T) {
	n := &node[T]{value: v, next: l.head}
	if l.head == nil {
		l.tail = n
	} else {
		l.head.prev = n
	}
	l.head = n
	l.size++
}

func (l *List[T]) find(v T) *node[T] {
	//lean:decreases length(n)
	for n := l.head; n != nil; n = n.next {
		if n.value == v {
			return n
		}
	}
	return nil
}

func (l *List[T]) Remove(v T) bool {
	n := l.find(v)
	if n == nil {
		return false
	}
	if n.prev == nil {
		l.head = n.next
	} else {
		n.prev.next = n.next
	}
	if n.next == nil {
		l.tail = n.prev
	} else {
		n.next.prev = n.prev
	}
	l.size--
	return true
}

func (l *List[T]) Index(v T) int {
	i := 0
	//lean:decreases length(n)
	for n := l.head; n != nil; n = n.next {
		if n.value == v {
			return i
		}
		i++
	}
	return -1
}

func (l *List[T]) Set(old, v T) {
	if n := l.find(old); n != nil {
		n.value = v
	}
}

//lean:requires l.head != nil
//lean:may_panic
func (l List[T]) First() T { return l.head.value }

//lean:may_panic
func (l List[T]) Last() T { return l.tail.value }

func leaf[E comparable](v E, key int) *tree[E] { return &tree[E]{value: v, key: key} }

//lean:may_panic
func (t *tree[T]) add(v T, key int) {
	t.kids = append(t.kids, leaf(v, key))
	t.first = &node[T]{value: v, next: t.first}
}

//lean:may_panic
func (t *tree[T]) sum() int {
	s := t.key
	for _, k := range t.kids {
		s += k.key
	}
	return s
}

//lean:may_panic
func (t *tree[T]) newest() T { return t.first.value }

// Ints uses one instance.
//
//lean:may_panic
func Ints(a, b, c, d int) (int, int, int, bool, int) {
	l := List[int]{}
	l.PushBack(a)
	l.PushFront(b)
	l.PushBack(c)
	i := l.Index(d % 4)
	ok := l.Remove(a)
	l.Set(c, d)
	return l.First(), l.Last(), i, ok, l.size
}

// Two has two lists of one instance, which have the same store.
//
//lean:may_panic
func Two(a, b int) (int, int, int, int) {
	l, m := &List[int]{}, &List[int]{}
	l.PushBack(a)
	m.PushBack(b)
	l.PushBack(b)
	m.PushFront(a + b)
	l.Set(a, b+1)
	return l.First(), l.Last(), m.First(), m.Last()
}

// Same has the types int and int64, which are one type in Lean.
//
//lean:may_panic
func Same(a int, b int64) (int, int64, int, int64) {
	l, m := &List[int]{}, &List[int64]{}
	l.PushBack(a)
	m.PushBack(b)
	m.PushBack(b + 1)
	l.PushFront(int(m.Last()))
	m.Set(b, int64(a))
	return l.First(), m.First(), l.Last(), m.Last()
}

// Mixed has instances at a string, a struct and a bool.
//
//lean:may_panic
func Mixed(s string, a int, x bool) (string, int, bool, int) {
	l, m, k := &List[string]{}, &List[Point]{}, &List[bool]{}
	l.PushBack(s)
	m.PushBack(Point{a, 1})
	k.PushBack(x)
	l.PushFront(s + "!")
	m.PushBack(Point{1, a})
	k.PushFront(!x)
	m.Set(Point{1, a}, Point{a, a})
	return l.First() + l.Last(), m.Last().X + m.First().Y, k.First(), l.Index(s) + m.Index(Point{a, 1})
}

// Tree has a node type that points to the other one.
//
//lean:may_panic
func Tree(a, b int, s string) (int, string, int) {
	t, u := leaf(s, a), leaf(a, b)
	t.add(s+"a", b)
	t.add(s+"b", 1)
	u.add(b, a)
	return t.sum(), t.newest(), u.newest() + u.sum()
}

// State has a node of a type that is not generic, and a variable that changes.
//
//lean:may_panic
func State(a, b int) (int, int) {
	c := &counter{n: a}
	l := &List[int]{}
	l.PushBack(c.n)
	total++
	c.n = b
	l.PushBack(c.n + total)
	c.n++
	return l.First() + c.n, l.Last()
}

// Nil calls a method on an empty list: it panics.
//
//lean:may_panic
func Nil(a int) int {
	l := &List[int]{}
	if a > 0 {
		l.PushBack(a)
	}
	return l.Last()
}

func one[T comparable](v T) *List[T] {
	l := &List[T]{}
	l.PushBack(v)
	return l
}

func both[T comparable](l *List[T], v, w T) {
	l.PushFront(v)
	l.PushBack(w)
}

// Explicit has calls with explicit type arguments.
//
//lean:may_panic
func Explicit(a int, b int64) (int, int, int64, int64) {
	l, m := one[int](a), (one[int64])(b)
	both[int64](m, b+1, 1)
	both[int](l, 2, a+1)
	return l.First(), l.Last(), m.First(), m.Last()
}

func setTop[T comparable](n *node[T], v T) {
	if n != nil {
		n.value = v
	}
}

//lean:may_panic
func later(a int, l *List[int], k *List[int64]) int {
	defer setTop(l.head, a)
	defer setTop[int64](k.head, 7)
	return l.First()
}

// Defer has deferred calls at two instances. They run after the result is read.
//
//lean:may_panic
func Defer(a int, b int64) (int, int, int64) {
	l, k := one[int](a+1), one[int64](b)
	r := later(a, l, k)
	return r, l.First(), k.First()
}
