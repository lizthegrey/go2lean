// Package input has type switches on a type parameter that the model does not
// have.
package input

type position interface{ uint16 | int32 }

type table[T position] struct {
	chain [16]T
	runs  int
}

// leaves can leave a case before its end: the model would lose the write.
func (t *table[T]) leaves(n int) int {
	switch t := any(t).(type) {
	case *table[uint16]:
		t.runs = n
		return 1
	case *table[int32]:
		t.runs = 2
	}
	return t.runs
}

// skips goes on with the loop from a case.
func (t *table[T]) skips(xs []int) {
	//lean:decreases len(xs) - i
	for i := 0; i < len(xs); i++ {
		switch t := any(t).(type) {
		case *table[uint16]:
			t.runs++
			continue
		}
		t.runs = 0
	}
}

// moves makes the variable of the case another pointer.
func (t *table[T]) moves(o *table[uint16]) {
	switch t := any(t).(type) {
	case *table[uint16]:
		t = o
		t.runs = 1
	}
}

// both uses the two names of one pointer.
func (t *table[T]) both() {
	switch u := any(t).(type) {
	case *table[uint16]:
		u.runs = 1
		t.runs = 2
	}
}

// later runs after the case.
func (t *table[T]) later() {
	switch t := any(t).(type) {
	case *table[uint16]:
		defer t.reset()
	}
}

func (t *table[T]) reset() { t.runs = 0 }

// loops has a loop in a case.
func (t *table[T]) loops() {
	switch t := any(t).(type) {
	case *table[uint16]:
		for i := range t.chain {
			t.chain[i] = 0
		}
	}
}

// more has a case for two types, and other a case for none of the union.
func (t *table[T]) more() {
	switch any(t).(type) {
	case *table[uint16], *table[int32]:
		t.runs = 1
	}
}

func (t *table[T]) other() {
	switch any(t).(type) {
	case nil:
		t.runs = 1
	}
}

// dflt uses the variable of the switch as an any.
func (t *table[T]) dflt() any {
	var x any
	switch u := any(t).(type) {
	case *table[uint16]:
		u.runs = 1
	default:
		x = u
	}
	return x
}

// words has two types that are one type in Lean.
type words interface{ int | int64 }

type wide[T words] struct{ n T }

func (w *wide[T]) size() int {
	n := 0
	switch any(w).(type) {
	case *wide[int]:
		n = 1
	case *wide[int64]:
		n = 2
	}
	return n
}

// plain has a constraint with no name.
type plain[T uint16 | int32] struct{ n int }

func (p *plain[T]) size() int {
	n := 0
	switch any(p).(type) {
	case *plain[uint16]:
		n = 1
	}
	return n
}

// value is a switch on a copy.
func value[T position](t table[T], x T) int {
	n := 0
	switch any(x).(type) {
	case uint16:
		n = 1
	}
	switch t := any(t).(type) {
	case table[uint16]:
		t.runs = 1
		n = t.runs
	}
	return n
}

// alias is a switch on another name for a place.
type holder[T position] struct{ t table[T] }

func (h *holder[T]) alias() {
	p := &h.t
	switch p := any(p).(type) {
	case *table[uint16]:
		p.runs = 1
	}
}

// keep keeps the pointer of a case, which is t.
func (t *table[T]) keep() int {
	var p *table[uint16]
	switch t := any(t).(type) {
	case *table[uint16]:
		p = t
	}
	t.runs = 9
	if p == nil {
		return 0
	}
	return p.runs
}

func read[T position](t *table[T], u *table[uint16]) int {
	switch t := any(t).(type) {
	case *table[uint16]:
		t.runs = 5
	}
	return u.runs
}

// twice gives one table two names, with two types in read.
func twice(x *table[uint16]) int { return read(x, x) }
