// Package errtree calls errors.Is, errors.As and errors.Unwrap in a program whose
// error types have Is, As and Unwrap methods with no effect (issue #872).
package errtree

import (
	"errors"
	"strings"
)

var ErrX = errors.New("x")

var errOther = errors.New("other")

// Code has Is and As, so the model does not have it.
type Code struct {
	code int
	err  error
}

func (e *Code) Error() string { return "code" }

func (e *Code) Is(target error) bool {
	if o, ok := target.(*Code); ok {
		return o.code == e.code
	}
	return target == ErrX || errors.Is(e.err, target)
}

func (e *Code) As(target any) bool {
	switch x := target.(type) {
	case **Code:
		*x = e
		return true
	case *Text:
		*x = Text("code")
		return true
	}
	return errors.As(e.err, target)
}

func (e *Code) Unwrap() error { return e.err }

type Text string

func (t Text) Error() string { return string(t) }

func (t Text) Is(target error) bool {
	switch target {
	case ErrX, errOther:
		return strings.HasPrefix(string(t), "x")
	}
	return false
}

// List has several errors.
type List struct{ errs []error }

func (l List) Error() string { return "list" }

func (l List) Unwrap() []error { return l.errs }

func (l List) Is(target error) bool {
	for _, err := range l.errs {
		if errors.Is(err, target) {
			return true
		}
	}
	return false
}

// Known is an error type of the model.
type Known struct{ n int }

func (k Known) Error() string { return "known" }

//lean:ensures true
func Is(err error) bool { return errors.Is(err, ErrX) }

//lean:ensures true
func Unwrap(err error) error { return errors.Unwrap(err) }

//lean:ensures true
func As(err error) int {
	var k Known
	if errors.As(err, &k) {
		return k.n
	}
	return 0
}
