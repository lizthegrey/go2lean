// Package trustederrwrite has trusted functions that only read an error, or give back
// another one (issues #942 and #1392).
package trustederrwrite

import (
	"errors"
	"fmt"
	"log"
)

type E struct{ n byte }

func (*E) Error() string { return "e" }

//lean:trusted
func text(err error) string { return err.Error() }

//lean:trusted
func print(err error) { log.Print(err) }

//lean:trusted
func as(err error) byte {
	var e *E
	if errors.As(err, &e) {
		return e.n
	}
	return 0
}

//lean:trusted
func is(err error) bool { return errors.Is(err, errors.ErrUnsupported) }

//lean:trusted
func wrap(err error) error { return fmt.Errorf("a: %w", err) }

//lean:trusted
func holds(err error) bool { e, ok := err.(*E); return ok && e.n == 1 }

// fresh writes only an error that it made.
//
//lean:trusted
func fresh(n byte) error { e := &E{}; e.n = n; return e }

//lean:may_panic
//lean:ensures true
func F(err error) bool {
	print(wrap(fresh(as(err))))
	return is(err) || holds(err) || text(err) == ""
}
