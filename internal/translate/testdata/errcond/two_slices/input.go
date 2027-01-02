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

//lean:ensures true
func two(p, q []error) error {
	if len(p) == 0 || len(q) == 0 || p[0] == nil {
		return nil
	}
	q[0] = nil
	return mk(p[0])
}

func Mk(e error) error { c := make(chan int); close(c); <-c; x := []error{e}; return two(x, x) }

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
