package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires e != nil
//lean:ensures true
func mk(e error) error { return &w{e, "x"} }

type T struct {
	e error
	n int
}

//lean:ensures true
func (t *T) get(m int) error {
	if t == nil || t.e == nil || m > t.n {
		return nil
	}
	return mk(t.e)
}

func Left(t *T) error { c := make(chan int); close(c); <-c; return t.get(1) }
