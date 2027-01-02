// Package ifacepointer has methods with the name of a method of an interface of the package. They
// have a pointer receiver, and an interface of the program holds a struct and no pointer to one in
// the model, so no call through the interface runs them. A caller that go2lean sees knows what
// they share (issue #1566).
package ifacepointer

type T struct{ x int }

// Bag is an interface that *List and Ring implement, each with a pointer.
type Bag interface {
	Add(v any)
	Values() []any
	Pair() (*T, *T)
}

type List struct{ es []any }

func (l *List) Add(v any) { l.es = append(l.es, v) }

func (l *List) Values() []any {
	out := make([]any, len(l.es))
	for i := range l.es {
		out[i] = l.es[i]
	}
	return out
}

func (l *List) Pair() (*T, *T) {
	t := &T{x: len(l.es)}
	return t, t
}

func Use(n int) (int, int) {
	l := &List{}
	l.Add(n)
	l.Add("a")
	v := l.Values()
	a, _ := v[0].(int)
	p, q := l.Pair()
	return a + len(v), p.x + q.x
}

// Size is an interface with a struct.
type Size interface{ Len() int }

type Box struct{ n int }

func (b Box) Len() int { return b.n }

func Total(n int) int {
	var s Size = Box{n}
	return s.Len()
}
