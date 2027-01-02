// Package baderrs uses errors of package errs that the model cannot compare.
package baderrs

import (
	"errors"

	"example.com/depvars/errs"
)

// Alike returns an error with an Is method.
func Alike() error { return errs.ErrAlike }

// IsAlike has a target with an Is method.
func IsAlike(err error) bool { return errors.Is(err, errs.ErrAlike) }

// EqAlike compares with a value of a type with an Is method.
func EqAlike(err error) bool { return err == errs.ErrAlike }

// Pointer returns a pointer to a constant's copy.
func Pointer() error {
	e := errs.ErrShort
	return &e
}

// Struct returns a struct of another package as an error.
func Struct() error { return errs.Code{N: 1} }

// IsStruct has a struct as a target.
func IsStruct(err error) bool { return errors.Is(err, errs.Code{N: 1}) }

// IsNew has a target that is a new error.
func IsNew(err error) bool { return errors.Is(err, errors.New("short buffer")) }

// Two compares two errors.
func Two(a, b error) bool { return a == b }
