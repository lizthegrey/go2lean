package fmtsprintfargs

import (
	"fmt"
	"io"
)

// The text of fmt.Sprintf(format, args...) is an input of the model (issue
// #1630). So an element of args can have a Format method, if the method ends and
// only writes to its fmt.State. This is the shape of github.com/pkg/errors.
type withMessage struct {
	cause error
	msg   string
}

func (w *withMessage) Error() string { return w.msg }

func (w *withMessage) Cause() error { return w.cause }

func (w *withMessage) Format(s fmt.State, verb rune) {
	switch verb {
	case 'v':
		if s.Flag('+') {
			fmt.Fprintf(s, "%+v\n", w.Cause())
			io.WriteString(s, w.msg)
			return
		}
		fallthrough
	case 's', 'q':
		io.WriteString(s, w.Error())
	}
}

// A frame prints itself with other verbs.
type frame int

func (f frame) Format(s fmt.State, verb rune) {
	switch verb {
	case 'v':
		f.Format(s, 's')
		f.Format(s, 'd')
	case 's':
		io.WriteString(s, "line ")
	case 'd':
		fmt.Fprint(s, int(f))
	}
}

//lean:ensures (result == nil) == (err == nil)
func Wrapf(err error, format string, args ...any) error {
	if err == nil {
		return nil
	}
	return &withMessage{cause: err, msg: fmt.Sprintf(format, args...)}
}

//lean:ensures true
func Texts(args []any) string {
	return fmt.Sprintf("a", args...) + fmt.Sprintf("b", args...)
}
