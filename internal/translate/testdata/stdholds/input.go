// Package stdholds prints errors in a program with a net.Addr whose String has no effect, and
// with a String that has one, which no error of the standard library calls (issue #826).
package stdholds

import (
	"errors"
	"fmt"
	"net"
	"time"
)

// N counts the calls of String of a counter.
var N int

type counter struct{}

func (counter) String() string { N++; return "" }

type addr struct{ n int }

func (addr) Network() string { return "" }

func (a addr) String() string { return fmt.Sprint(a.n) }

//lean:trusted
func operation() error { return &net.OpError{Op: "a", Addr: addr{}, Err: errors.New("b")} }

// at is not in the model, and its text has a type of the standard library with no value of
// the program inside.
type at[T any] struct {
	when time.Time
	t    T
}

func (e at[T]) Error() string { return fmt.Sprint(e.when) }

// Print prints an error.
//
//lean:may_panic
func Print(err error) string {
	fmt.Println(operation(), err)
	return operation().Error()
}
