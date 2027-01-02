// Package cyclereject has stores that make a node reach itself: the model has no cycle, so a proof
// of these functions would be false (issue #1877).
package cyclereject

type T struct {
	next *T
	l, r *T
	k    int
}

func id(t *T) *T { return t }

func wrap(t *T) *T { return &T{next: t} }

func two(t *T) (*T, int) { return t, 2 }

func pr(k int) (*T, *T) { a := &T{k: k}; return a, &T{next: a} }

func (t *T) me() *T { return t }

type W struct{ t *T }

func Two(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	a.next = b
	return a.next.next.next == nil
}

func Three(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	c := &T{next: b}
	a.next = c
	return a.next.next.next.next == nil
}

func Tree(x int) bool {
	t := &T{k: 1}
	u := &T{l: t}
	t.r = u
	return t.r.l.r == nil
}

func Id(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	a.next = id(b)
	return a.next.next.next == nil
}

func Wrap(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	a.next = wrap(b)
	return a.next.next.next.next == nil
}

func Lit(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	a.next = &T{next: b}
	return a.next.next.next.next == nil
}

func Tuple(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	a.next, a.k = b, 3
	return a.next.next.next == nil
}

func Bnext(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	a.next = b.next
	return a.next.next == nil
}

func Valaddr(x int) bool {
	a := &T{k: 1}
	b := T{next: a}
	a.next = &b
	return a.next.next.next == nil
}

func Deep(x int) bool {
	a := &T{k: 1, next: &T{}}
	b := &T{next: a}
	a.next.next = b
	return a.next.next.next.next.next == nil
}

func Inner(x int) bool {
	a := &T{k: 1}
	w := W{t: a}
	b := &T{next: w.t}
	a.next = b
	return a.next.next.next == nil
}

func Inner2(x int) bool {
	a := &T{k: 1}
	w := W{t: &T{next: a}}
	a.next = w.t
	return a.next.next.next == nil
}

func Branch(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	if x > 0 {
		a.next = b
	}
	return a.next == nil || a.next.next.next == nil
}

func Star(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	*a = T{next: b}
	return a.next.next.next == nil
}

func Star2(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	*a = *b
	return a.next.next == nil
}

func Var(x int) bool {
	var a = &T{k: 1}
	var b = &T{next: a}
	a.next = b
	return a.next.next.next == nil
}

func Slice(x int) bool {
	a := &T{k: 1}
	xs := []*T{&T{next: a}}
	a.next = xs[0]
	return a.next.next.next == nil
}

func Both(x int) bool {
	a := &T{k: 1}
	b := &T{l: a, r: a}
	a.next = b.l
	return a.next.next == nil
}

func Tupcall(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	a.next, a.k = two(b)
	return a.next.next.next == nil
}

func Pair(x int) bool {
	a, b := pr(x)
	a.next = b
	return a.next.next.next == nil
}

func Swapn(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	a.next, b.next = b.next, a.next
	return a.next == nil || a.next.next == nil
}

func Deep7(x int) bool {
	a := &T{k: 1}
	b := &T{next: &T{next: &T{next: &T{next: &T{next: &T{next: &T{next: &T{next: a}}}}}}}}
	a.next = b
	return a.next.next.next.next.next.next.next.next.next.next == nil
}

func Deep7b(x int) bool {
	a := &T{k: 1}
	b := &T{next: &T{next: &T{next: &T{next: &T{next: &T{next: &T{next: &T{next: a}}}}}}}}
	a.next = b.next.next.next.next.next.next.next
	return a.next.next.next == nil
}

func StructArr(x int) bool {
	a := &T{k: 1}
	xs := [2]*T{&T{next: a}, nil}
	a.next = xs[0]
	return a.next.next.next == nil
}

func MethodVal(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	a.next = b.me()
	return a.next.next.next == nil
}

func Opassign(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	p := &a.next
	*p = b
	return a.next.next.next == nil
}

func Second(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	a.k, a.next = x, b
	return a.next.next.next == nil
}

func TwoNodes(x int) bool {
	a := &T{k: 1}
	b := &T{next: a}
	c := &T{k: x}
	a.next = &T{l: c, r: b}
	return a.next.r.next.next == nil
}

// A cycle over two or three targets of one statement.

func Over1(x int) bool {
	a, c := &T{k: 1}, &T{k: 3}
	b := &T{next: a}
	a.next, c.next = c, b
	return a.next.next == nil
}

func Over2(x int) bool {
	a, c := &T{k: 1}, &T{k: 3}
	b := &T{next: a}
	c.next, a.next = b, c
	return a.next.next == nil
}

func Over3(x int) bool {
	a, c := &T{k: 1}, &T{k: 3}
	b := &T{next: a}
	a.next, c.next = id(c), b
	return a.next.next == nil
}

func Over4(x int) bool {
	a, c := &T{k: 1}, &T{k: 3}
	b := &T{next: a}
	*a, c.next = T{next: c}, b
	return a.next.next == nil
}

func Over5(x int) bool {
	a, c := &T{k: 1}, &T{k: 3}
	b := &T{next: a}
	a.next, *c = c, *b
	return a.next.next == nil
}

func Over6(x int) bool {
	a, c := &T{k: 1}, &T{k: 3}
	b := &T{next: a}
	a.next, *c = c, T{next: b}
	return a.next.next == nil
}

func Over7(x int) bool {
	a, c := &T{k: 1}, &T{k: 3}
	w := W{t: a}
	a.next, c.next = c, w.t
	return a.next.next == nil
}

func Over8(x int) bool {
	a, c := &T{k: 1}, &T{k: 3}
	xs := []*T{a, c}
	xs[0].next, xs[1].next = c, a
	return xs[0].next.next == nil
}

func Over9(x int) bool {
	a, c, d := &T{k: 1}, &T{k: 3}, &T{}
	b := &T{next: a}
	a.next, c.next, d.next = c, d, b
	return a.next.next.next == nil
}
