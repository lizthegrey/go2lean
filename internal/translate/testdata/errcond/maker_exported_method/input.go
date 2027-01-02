package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

type B struct{ e error }

//lean:requires x.e != nil
//lean:ensures true
func (x B) Mk() error { return &w{x.e, "x"} }

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
