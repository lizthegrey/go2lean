package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

type b struct{ e error }

//lean:requires x.e != nil
//lean:ensures true
func (x b) mk() error { return &w{x.e, "x"} }

//lean:trusted
//lean:ensures true
func ap(f func() error) error { return f() }

//lean:ensures true
func G() error { return ap(b{}.mk) }

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
