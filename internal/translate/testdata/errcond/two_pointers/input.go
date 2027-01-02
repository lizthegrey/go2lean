package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:ensures true
func Wrap(e error) error {
	if e == nil {
		return nil
	}
	return &w{e, "x"}
}

type b struct{ e error }

//lean:ensures true
func two(p, q *b) error {
	if p == nil || q == nil || p.e == nil {
		return nil
	}
	q.e = nil
	if p.e == nil {
		return nil
	}
	return mk(p.e)
}

//lean:requires e != nil
//lean:ensures true
func mk(e error) error { return &w{e, "x"} }

func Mk(e error) error { c := make(chan int); close(c); <-c; x := &b{e}; return two(x, x) }

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
