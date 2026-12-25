// Package useerrs uses the constant errors of package errs (issue #40).
package useerrs

import (
	"errors"
	"fmt"

	"example.com/depvars/errs"
)

// Short returns a constant of another package as an error.
//
//lean:ensures (n < 0) == errors.Is(err, errs.ErrShort)
//lean:ensures (n < 0) == (err == errs.ErrShort)
//lean:ensures err != errs.ErrOther && !errors.Is(err, errs.ErrNew)
func Short(n int) (err error) {
	if n < 0 {
		return errs.ErrShort
	}
	return nil
}

// Kind compares with constants on each side.
//
//lean:ensures (result == 1) == errors.Is(err, errs.ErrShort)
//lean:ensures result == 2 ==> errs.ErrOther == err
func Kind(err error) int {
	if errors.Is(err, errs.ErrShort) {
		return 1
	}
	if errs.ErrOther == err {
		return 2
	}
	if err != errs.ErrShort && errors.Is(err, errs.Error("third")) {
		return 3
	}
	return 0
}

// Wrap wraps a constant of another package.
//
//lean:ensures errors.Is(err, errs.ErrShort) && err != errs.ErrShort
func Wrap(n int) (err error) { return fmt.Errorf("%w: at %d", errs.ErrShort, n) }

// Local has the text of an error of package errs, and it is another type.
type Local string

func (e Local) Error() string { return string(e) }

// Clash returns an error with the text of errs.ErrShort.
//
//lean:ensures !errors.Is(err, errs.ErrShort) && errors.Is(err, Local("short buffer"))
func Clash() (err error) { return Local("short buffer") }

// Find finds a value of an error type of another package.
//
//lean:ensures ok && e == errs.ErrOther
func Find() (e errs.Error, ok bool) {
	ok = errors.As(Wrap2(), &e)
	return e, ok
}

// Wrap2 wraps a sentinel and a constant.
func Wrap2() error { return fmt.Errorf("%w, %w", errs.ErrNew, errs.ErrOther) }
