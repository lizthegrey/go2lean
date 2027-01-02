// Package errorfsentinel has package-level errors that fmt.Errorf makes from
// constants. run-diff compares their text and their identity with Go.
package errorfsentinel

import (
	"errors"
	"fmt"
)

const maxLen = 256

const unit string = "bytes"

var (
	ErrInt   = fmt.Errorf("too long (max %d bytes)", maxLen)
	ErrMixed = fmt.Errorf("%v %s, %t, %v, %d%%, %v é", int8(-5), unit, true, "x", 'a', uint64(1<<64-1))
	ErrPlain = fmt.Errorf("plain")
	ErrNew   = errors.New("plain")
)

func pick(n uint8) error {
	switch n % 5 {
	case 0:
		return ErrInt
	case 1:
		return ErrMixed
	case 2:
		return ErrPlain
	case 3:
		return ErrNew
	}
	return fmt.Errorf("plain")
}

func Text(n uint8) string { return pick(n).Error() }

// Same compares the errors, not their texts: three of them have one text.
func Same(n uint8) (bool, bool, bool, bool) {
	err := pick(n)
	return err == ErrInt, err == ErrMixed, err == ErrPlain, err == ErrNew
}

func Is(n uint8) (bool, bool) {
	err := errors.Join(errors.New("other"), pick(n))
	return errors.Is(err, ErrPlain), errors.Is(err, ErrNew)
}

func Unwraps(n uint8) bool { return errors.Unwrap(pick(n)) != nil }
