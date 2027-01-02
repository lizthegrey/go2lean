// Package trustedrecover has //lean:trusted functions that recover a value and do not write its
// memory (issue #1419).
package trustedrecover

import (
	"errors"
	"fmt"
	"log"
)

type failure struct{ n int }

func (f *failure) Error() string { return "failure" }

var errEnd = errors.New("end")

//lean:trusted
func text(f func()) (s string) {
	defer func() { s = fmt.Sprint(recover()) }()
	f()
	return ""
}

//lean:trusted
func asError(f func()) (err error) {
	defer func() {
		switch r := recover().(type) {
		case nil:
		case error:
			err = r
		default:
			err = fmt.Errorf("panic: %v", r)
		}
	}()
	f()
	return nil
}

//lean:trusted
func again(f func()) (n int) {
	defer func() {
		if r := recover(); r != nil {
			log.Println(r)
			e, ok := r.(*failure)
			if !ok {
				panic(r)
			}
			n = e.n
		}
	}()
	f()
	return 0
}

//lean:trusted
func wrapped(f func(), n int) {
	defer func() {
		r := recover()
		switch x := r.(type) {
		case string:
			panic(x)
		case *failure:
			panic(x)
		}
		if e, ok := r.(error); ok && n == 0 {
			panic(e)
		} else if ok {
			panic(fmt.Errorf("x: %w", r.(error)))
		}
		panic(fmt.Errorf("x: %v", r))
	}()
	f()
}

//lean:trusted
func inside(f func()) (n int) {
	defer func() {
		var e *failure
		if err, ok := recover().(error); ok && errors.As(err, &e) && !errors.Is(err, errEnd) {
			n = e.n
		}
	}()
	f()
	return 0
}

//lean:trusted
func ends(f func()) (ok bool) {
	defer func() { ok = recover() == nil }()
	f()
	return true
}

// Uses calls them.
//
//lean:may_panic
func Uses(err error) (n int) {
	f := func() { panic(fmt.Errorf("x: %w", err)) }
	_ = asError(f)
	if ends(f) {
		n++
	}
	return n + len(text(f)) + again(f) + inside(f)
}
