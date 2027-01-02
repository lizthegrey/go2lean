// Package structself has structs that name themselves, which Lean can define, and two marked
// structs that point to each other (issue #1810).
package structself

// chain points to itself.
type chain struct {
	next *chain
	v    int
}

func (c *chain) Val() int { return c.v }

// gchain too, and it is generic.
type gchain[T any] struct {
	next *gchain[T]
	v    T
}

func (c *gchain[T]) Val() T { return c.v }

// holder has two fields of a type that points to itself.
type holder struct {
	a, b *chain
	g    gchain[int]
}

func (h holder) Both() bool { return h.a != nil && h.b != nil }

// box is generic, and wraps holds a box of a type that it does not lead back to.
type box[T any] struct{ v T }

type wraps struct{ b box[chain] }

func (w wraps) Val() int { return w.b.v.v }

//lean:heap
type left struct {
	r *right
	v int
}

//lean:heap
type right struct {
	l *left
	v int
}

func (l *left) Val() int { return l.v }

func (r *right) Val() int { return r.v }

// inBox names itself as the argument of a generic type, which Lean can define too.
type inBox struct {
	b box[*inBox]
	v int
}

func (x inBox) Val() int { return x.v }

// pair names itself with its own type parameters, and so does gInBox.
type pair[K, V any] struct {
	next *pair[K, V]
	k    K
	v    V
}

func (x pair[K, V]) Val() V { return x.v }

type gInBox[T any] struct {
	b box[*gInBox[T]]
	v T
}

func (x gInBox[T]) Val() T { return x.v }

// tagged has a tag for its addresses, so an address of another instance does not name it.
//
//lean:heap
type tagged[X any] struct {
	next *tagged[int]
	kids []*tagged[X]
	v    X
}
