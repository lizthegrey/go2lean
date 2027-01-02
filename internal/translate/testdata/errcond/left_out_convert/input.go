package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

type y struct {
	cause error
	msg   string
}

func Bad(c chan int) error {
	select {
	case <-c:
	}
	v := y{}
	return (*w)(&v)
}

//lean:requires err != nil
func Text(err error) string { return err.Error() }
