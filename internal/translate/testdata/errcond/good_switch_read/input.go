package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

func Good(err error, c chan int) string {
	select {
	case <-c:
	}
	switch p := err.(type) {
	case *w:
		return p.msg
	}
	return ""
}

//lean:requires err != nil
func Text(err error) string { return err.Error() }
