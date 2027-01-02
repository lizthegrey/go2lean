package errcond

import "errors"

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

func Bad(err error, c chan int) error {
	select {
	case <-c:
	}
	var p *w
	if errors.As(err, &p) {
		p.cause = nil
	}
	return err
}

//lean:requires err != nil
func Text(err error) string { return err.Error() }
