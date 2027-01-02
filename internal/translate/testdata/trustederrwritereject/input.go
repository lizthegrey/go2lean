// Package trustederrwritereject has trusted functions that write the memory of an error
// that the caller has (issues #942 and #1392).
package trustederrwritereject

import (
	"errors"
	"io/fs"
)

type E struct{ n byte }

func (*E) Error() string { return "e" }

type H struct{ err error }

//lean:trusted
func set(e error) { e.(*E).n = 7 }

//lean:ensures r == 0
func F() (r byte) {
	var err error = &E{0}
	set(err)
	var t *E
	if errors.As(err, &t) {
		return t.n
	}
	return 1
}

//lean:trusted
func std(err error) {
	var p *fs.PathError
	if errors.As(err, &p) {
		p.Op = "zz"
	}
}

//lean:trusted
func other(err error) { var e *E; p := &e; errors.As(err, p); (*p).n = 7 }

//lean:trusted
func inField(h *H) { h.err.(*E).n = 7 }

//lean:trusted
func inSlice(errs []error) {
	for _, err := range errs {
		err.(*E).n = 7
	}
}

//lean:trusted
func joined(err error) {
	err.(interface{ Unwrap() []error }).Unwrap()[0] = errors.New("zz")
}

//lean:trusted
func helper(err error) { write(err) }

func write(err error) {
	if e, ok := err.(*E); ok {
		e.n = 7
	}
}

//lean:trusted
func literal(err error) {
	var e *E
	if errors.As(err, &e) {
		func() { e.n = 7 }()
	}
}

//lean:may_panic
//lean:ensures true
func G(err error, h *H) {
	std(err)
	other(err)
	inField(h)
	inSlice([]error{err})
	joined(err)
	helper(err)
	literal(err)
}
