package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires e != nil
//lean:ensures result != nil
func Wrap(e error) error { return &w{e, "x"} }

//lean:ensures true
func G() error {
	f := func() error { return Wrap(nil) }
	return f()
}

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
