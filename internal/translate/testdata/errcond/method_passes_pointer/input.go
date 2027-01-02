package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires err != nil
func Text(err error) string { return err.Error() }

func clear(x *w) {
	if x != nil {
		x.cause = nil
	}
}

//lean:ensures true
func (w *w) reset() { clear(w) }
