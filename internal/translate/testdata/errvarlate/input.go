// Package errvarlate has package-level variables with a value of an error type of the
// package: the model has each after the ErrType instance that it needs (issue #1767).
package errvarlate

import "errors"

type VE struct{ N int }

func (v VE) Error() string { return "ve" }

type SE string

func (s SE) Error() string { return string(s) }

type PE struct {
	N  int
	In error
}

func (p *PE) Error() string { return name(p.N) }

func (p *PE) Unwrap() error { return p.In }

// name is a function that an Error method calls, and names a variable that it reads.
func name(n int) string { return names[n&1] }

var names = []string{"a", "b"}

// ErrAlias and ErrP need ErrV, and the order of Go is not the one of the source.
var (
	ErrAlias       = ErrP
	ErrP     error = &PE{N: 1, In: ErrV}
	ErrV     error = VE{1}
	ErrS     error = SE("s")
	All            = [2]error{ErrV, ErrS}
)

// Plain is no error: it needs no instance, and an Error method could use it.
var Plain = VE{3}

func V(n int) error {
	if n == 0 {
		return ErrV
	}
	return ErrAlias
}

func IsVE(n int) bool {
	var v VE
	ok := errors.As(V(n), &v)
	return ok && v.N == 1
}

func Text(n int) string { return All[n&1].Error() }

func Get() int { return Plain.N }
