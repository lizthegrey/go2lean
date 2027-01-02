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
func (t *T) get(e error) error {
	if t == nil || e == nil {
		return nil
	}
	t.set()
	return mk(e)
}

func (t *T) set() { t.n = 2 }

func Left(t *T, e error) error { c := make(chan int); close(c); <-c; return t.get(e) }
