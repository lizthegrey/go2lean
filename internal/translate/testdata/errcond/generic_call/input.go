package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires err != nil
func Text(err error) string { return err.Error() }

func id[E error](e E) error { return e }

//lean:requires e != nil
func F(e error) error { return id(&w{e, "x"}) }
