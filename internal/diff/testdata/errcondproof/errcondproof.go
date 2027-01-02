// Package errcondproof has error types whose Error method can panic for some
// values. The proof of each function Good… builds, and that of each function
// Bad… fails, because it makes an error of such a value (issue #1630).
package errcondproof

import "errors"

type wrap struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *wrap) Error() string { return w.cause.Error() }

//lean:requires w != nil
func (w *wrap) Unwrap() error { return w.cause }

// A value receiver, and a condition on an integer.
type ratio struct{ a, b int }

//lean:requires r.b != 0
//lean:ensures result == "big" || result == "small"
func (r ratio) Error() string {
	if r.a/r.b > 1 {
		return "big"
	}
	return "small"
}

//lean:requires e != nil
//lean:ensures result != nil
func Good(e error) error { return &wrap{e, "x"} }

//lean:requires e != nil
//lean:ensures result != nil
func GoodTwice(e error) error { return &wrap{&wrap{e, "x"}, "y"} }

//lean:requires b > 0
//lean:ensures result != nil
func GoodValue(a, b int) error { return ratio{a, b} }

// GoodText reads the text of any error: each error that is a wrap or a ratio is
// a good one.
//
//lean:requires err != nil
func GoodText(err error) string { return err.Error() }

//lean:ensures err == nil ==> result == nil
func GoodIf(err error) error {
	if err == nil {
		return nil
	}
	return &wrap{err, "x"}
}

// GoodAgain makes an error of a value that errors.As gives back, after a check.
//
//lean:ensures true
func GoodAgain(err error) error {
	var w *wrap
	if errors.As(err, &w) {
		if w.cause != nil {
			return &wrap{w.cause, w.msg}
		}
	}
	return nil
}

//lean:ensures result != nil
func Bad() error { return &wrap{nil, "x"} }

//lean:ensures result != nil
func BadParam(e error) error { return &wrap{e, "x"} }

//lean:ensures result != nil
func BadValue(a, b int) error { return ratio{a, b} }

//lean:ensures result != nil
func BadZero() error { return &wrap{} }

// BadPanic must not have a proof: Go returns.
//
//lean:may_panic
//lean:ensures false
func BadPanic() error { return &wrap{nil, "x"} }

// BadRecover must not have a proof: Go gives 2.
//
//lean:ensures n == 1
func BadRecover() (n int) {
	defer func() {
		if recover() != nil {
			n = 1
		}
	}()
	var e error = &wrap{nil, "x"}
	if e != nil {
		return 2
	}
	return 3
}

// BadCaller reaches the condition through another function.
//
//lean:may_panic
//lean:ensures false
func BadCaller() error { return Good(nil) }

// BadAs writes the value that errors.As gives, and makes an error of it.
//
//lean:ensures true
func BadAs(err error) error {
	var w ratio
	if errors.As(err, &w) {
		w.b = 0
		return w
	}
	return nil
}
