package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

func (w *w) Reset(c chan int) {
	select {
	case <-c:
	}
	*w = w0()
}

func w0() (r w) { return }

//lean:requires err != nil
func Text(err error) string { return err.Error() }
