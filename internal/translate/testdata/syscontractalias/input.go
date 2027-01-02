// Package input calls functions with a contract from a concurrent program,
// with arguments that can share memory (issue #1279).
package input

type box struct{ n, m int }

type node struct {
	n    int
	next *node
}

//lean:requires p != nil && q != nil
//lean:ensures *p == 1
func set(p, q *int) {
	*p = 1
	*q = 2
}

//lean:requires b != nil && p != nil
//lean:ensures b.n == 1
func (b *box) set(p *int) {
	b.n = 1
	*p = 2
}

//lean:requires a != nil && b != nil
//lean:ensures result == (a.n < b.n)
func less(a, b *box) bool { return a.n < b.n }

// No contract: it has a sequential model only because set2 calls it.
func swap(p, q *int) { *p, *q = *q, *p }

//lean:ensures result == 2
func set2() int {
	n, m := 1, 2
	swap(&n, &m)
	return n
}

func through(p, q *int) {
	set(p, q)
}

// The two arguments can be the same, and its sequential model does not know.
func both(p, q *int) {
	if p != nil && q != nil {
		set(p, q)
	}
}

//lean:ensures result == 1
func seq() int {
	n, m := 0, 0
	both(&n, &m)
	return n
}

type self struct {
	n int
	p *int
}

//lean:requires x != nil && x.p != nil
//lean:ensures x.n == 1
func (x *self) set() {
	x.n = 1
	*x.p = 2
}

type two struct{ a, b *int }

//lean:requires x != nil && x.a != nil && x.b != nil
//lean:ensures *x.a == 1
func setTwo(x *two) {
	*x.a = 1
	*x.b = 2
}

//lean:system
func Run() {
	n, m := 0, 0
	var b, c box
	p := &n
	set(&n, &m)     // two variables
	set(&b.n, &c.n) // two variables
	b.set(&n)       // two variables
	ok := less(&b, &b)
	_ = ok       // less writes nothing
	swap(&n, &n) // no contract
	set(&n, &n)
	set(p, &n)
	set(&b.n, &b.m) // two fields
	b.set(&b.n)
	through(&n, &n)
	both(&n, &n)
	var x self
	x.p = &x.n
	x.set()
	w := two{a: &n, b: &n}
	setTwo(&w)
	done := make(chan bool)
	go func() {
		set(&n, &n)
		done <- true
	}()
	<-done
}
