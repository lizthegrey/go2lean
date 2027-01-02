package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires w != nil && w.msg != ""
func (w *w) Unwrap() error { return w.cause }

//lean:requires e != nil
//lean:ensures result != nil
func Wrap(e error) error { return &w{e, "x"} }
