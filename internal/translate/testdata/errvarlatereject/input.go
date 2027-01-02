// Package errvarlatereject has uses of a variable with a value of an error type where the
// model needs the variable before the instance of the type (issue #1767).
package errvarlatereject

type VE struct{ N int }

func (v VE) Error() string { return text(v) }

// text is called by the Error method, and reads a variable that needs the instance.
func text(v VE) string {
	if v.N == 0 && ErrV != nil {
		return "zero"
	}
	return "ve"
}

var ErrV error = VE{1}

type UE struct{ N int }

func (u UE) Error() string { return "ue" }

func (u UE) Unwrap() error {
	if u.N == 0 {
		return ErrU
	}
	return nil
}

var ErrU error = UE{1}

type IE struct{ N int }

func (i IE) Error() string { return "ie" }

var ErrI error = IE{1}

// last changes, and its first value needs the instance.
var last error = IE{2}

func Set() { last = nil }

func Last() error { return last }

// An init function that makes an error, and one that reads a variable that needs the instance.

var first, second error

func init() { first = IE{3} }

func init() { second = ErrI }

func First() bool { return first == nil && second == nil }
