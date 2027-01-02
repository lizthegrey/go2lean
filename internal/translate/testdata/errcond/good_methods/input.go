package errcond

import "fmt"

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires err != nil
func Text(err error) string { return err.Error() }

func (w *w) Format(s fmt.State, verb rune) { fmt.Fprint(s, w.msg, w.cause) }

func (w *w) Cause() error { return w.cause }
