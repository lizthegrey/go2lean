package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

func set(p *error) { *p = nil }

func Bad(err error, c chan int) error {
	select {
	case <-c:
	}
	if p, ok := err.(*w); ok {
		set(&p.cause)
	}
	return err
}

//lean:requires err != nil
func Text(err error) string { return err.Error() }
