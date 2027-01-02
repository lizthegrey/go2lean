package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:may_panic
//lean:ensures result != nil
func Wrap(e error) error { return &w{e, "x"} }

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
