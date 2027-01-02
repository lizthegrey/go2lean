package errtextcontract

import "errors"

// A contract can have the text of an error.

// withMsg needs a bound of the text of its cause: a concatenation must not pass
// 2^63 bytes.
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
