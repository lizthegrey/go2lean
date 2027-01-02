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

//lean:requires p != nil
//lean:ensures true
func two(p *b) error { return Wrap(p.e) }

//lean:ensures true
func G(e error) error { x := &b{e}; return two(x) }

func Mk(e error) error { c := make(chan int); close(c); <-c; return Wrap(e) }

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
