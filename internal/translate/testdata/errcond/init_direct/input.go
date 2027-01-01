package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

var e0 error

func init() { e0 = mk(nil) }

//lean:requires e != nil
func mk(e error) error { return &w{e, "x"} }

//lean:ensures true
func F(err error) bool { return err == nil }
