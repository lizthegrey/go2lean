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
func (w *w) Cause() error {
	if w == nil {
		return nil
	}
	return w.cause
}

//lean:requires w != nil
func (w *w) size() int { return len(w.msg) }

//lean:requires w != nil
func (w *w) twice() int { return w.size() + w.size() }

//lean:ensures true
func (w w) with(msg string) string { w.msg = msg; return w.msg }

//lean:requires err != nil
func Wrap(err error) error { return &w{err, "x"} }
