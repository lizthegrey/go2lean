// Package errtextproof has contracts with the text of an error. The proofs of
// the functions Bad… fail.
package errtextproof

import "errors"

type withMsg struct {
	msg   string
	cause error
}

//lean:requires e != nil && e.cause != nil && len(e.msg) <= 1<<61 && len(e.cause.Error()) <= 1<<62
func (e *withMsg) Error() string { return e.msg + ": " + e.cause.Error() }

//lean:requires len(msg) <= 1<<61 && len(err.Error()) <= 1<<62
//lean:ensures (result == nil) == (err == nil)
func Wrap(err error, msg string) error {
	if err == nil {
		return nil
	}
	return &withMsg{msg, err}
}

//lean:ensures result.Error() == msg
func New(msg string) error { return errors.New(msg) }

//lean:requires err != nil
//lean:ensures result == err.Error()
func Text(err error) string { return err.Error() }

// BadNoBound has no bound of the text, so Error can panic for the result.
//
//lean:ensures (result == nil) == (err == nil)
func BadNoBound(err error, msg string) error {
	if err == nil {
		return nil
	}
	return &withMsg{msg, err}
}

// BadNil calls Error of an error that can be nil.
//
//lean:ensures result == err.Error()
func BadNil(err error) string { return err.Error() }

//lean:requires err != nil
//lean:ensures result.Error() == err.Error()
func BadOther(err error) error { return errors.New("other") }

// BadNotNil: the text does not tell if an error is nil.
//
//lean:requires err.Error() == ""
//lean:ensures result
func BadNotNil(err error) bool { return err == nil }
