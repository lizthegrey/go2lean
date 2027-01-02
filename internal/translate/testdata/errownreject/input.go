// Package errownreject has error types whose Error or Unwrap method makes an error of the
// type itself. The model of the type needs these methods first (issue #1679).
package errownreject

// Self gives itself.
type Self struct{ n int }

func (e Self) Error() string { return "self" }

func (e Self) Unwrap() error { return e }

// Text makes one in Error, as a pointer.
type Text struct{ n int }

func (e *Text) Error() string {
	if e != nil && e.n > 0 {
		var err error = &Text{e.n - 1}
		return err.Error()
	}
	return ""
}

// Through makes one in a function that Unwrap calls.
type Through struct{ n int }

func through() error { return Through{} }

func (e Through) Error() string { return "through" }

func (e Through) Unwrap() error { return through() }

// A and B give each other.
type A struct{ n int }

func (e A) Error() string { return "a" }

func (e A) Unwrap() error { return B{} }

type B struct{ n int }

func (e B) Error() string { return "b" }

func (e B) Unwrap() error { return A{} }

// Good gives an error of another type, and a function makes a Good.
type Good struct{ n int }

func (e Good) Error() string { return "good" }

func (e Good) Unwrap() error { return Leaf{e.n} }

type Leaf struct{ n int }

func (e Leaf) Error() string { return "leaf" }

func Make() error { return Good{1} }
