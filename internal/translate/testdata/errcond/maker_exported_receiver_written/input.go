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
func (t *T) Get(e error) error {
	if t == nil || t.e == nil || e == nil {
		return nil
	}
	t.n = 2
	return mk(e)
}
