package errcond

type w struct {
	error
	n int
}

//lean:requires err != nil
func Text(err error) string { return err.Error() }

//lean:requires w != nil
func (w *w) Unwrap() error { return w.error }

//lean:requires err != nil
func Wrap(err error) error { return &w{err, 1} }
