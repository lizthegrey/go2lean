package errcond

type w struct {
	Cause error
	msg   string
}

//lean:requires w != nil && w.Cause != nil
func (w *w) Error() string { return w.Cause.Error() }

//lean:requires err != nil
func Text(err error) string { return err.Error() }
