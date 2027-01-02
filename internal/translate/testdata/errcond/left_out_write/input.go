package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires err != nil
func Text(err error) string { return err.Error() }

func (w *w) Set(c chan int) {
	select {
	case <-c:
	}
	w.cause = nil
}
