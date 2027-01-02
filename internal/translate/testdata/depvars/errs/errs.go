// Package errs has error types that other packages use.
package errs

import "errors"

// Error is an error whose values are constants, as in pierrec/lz4.
type Error string

func (e Error) Error() string { return string(e) }

// The errors of the package.
const (
	ErrShort Error = "short buffer"
	ErrOther Error = "other"
)

// Alike says that it is each other error, so the model does not have it.
type Alike string

func (e Alike) Error() string { return string(e) }

// Is reports true for each target.
func (e Alike) Is(error) bool { return true }

// ErrAlike is a constant of a type that the model does not have.
const ErrAlike Alike = "alike"

// Code is an error type that is a struct.
type Code struct{ N int }

func (c Code) Error() string { return "code" }

// ErrNew is a sentinel.
var ErrNew = errors.New("new")
