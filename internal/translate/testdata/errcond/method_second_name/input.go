package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires err != nil
func Text(err error) string { return err.Error() }

//lean:ensures true
func (w *w) clear() {
	x := w
	if x != nil {
		x.cause = nil
	}
}
