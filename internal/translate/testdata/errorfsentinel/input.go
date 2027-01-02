// Package errorfsentinel has package-level errors that fmt.Errorf makes from
// constants: each is a sentinel, as with errors.New.
package errorfsentinel

import (
	"errors"
	"fmt"
)

const MaxLen = 256

const unit string = "bytes"

var (
	ErrTooLong = fmt.Errorf("version string is too long (max %d bytes)", MaxLen)
	ErrMixed   = fmt.Errorf("%v %s, %t, %v, %d%%, é", int8(-5), unit, true, "x", 'a')
	ErrPlain   = fmt.Errorf("plain")
	ErrNew     = errors.New("100% new")
)

//lean:ensures len(s) > MaxLen ==> result == ErrTooLong
//lean:ensures len(s) <= MaxLen ==> result == nil
func Check(s string) error {
	if len(s) > MaxLen {
		return ErrTooLong
	}
	return nil
}

// Same is true only for the variable, not for another error with its text.
//
//lean:ensures true
func Same(err error) bool {
	return errors.Is(err, ErrTooLong) || err == ErrPlain
}

//lean:ensures true
func Texts() string {
	return ErrTooLong.Error() + ErrMixed.Error() + ErrPlain.Error() + ErrNew.Error()
}
