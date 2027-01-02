package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires err != nil
func Text(err error) string { return err.Error() }

func Bad(c chan int) error {
	select {
	case <-c:
	}
	var x w
	return &x
}
