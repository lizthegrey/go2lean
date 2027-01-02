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

//lean:trusted
//lean:ensures true
func ap(f func(error) error) error { return f(nil) }

//lean:ensures true
func G() error { return ap(Wrap) }

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
