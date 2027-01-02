package errcond

type wrap struct{ cause error }

//lean:requires w != nil && w.cause != nil
func (w *wrap) Error() string { return "wrap" }

func (w *wrap) Cause() error { return w.cause }

//lean:requires err != nil
func Make(err error) error { return &wrap{err} }

// keep is code with no proof, which could do anything with w.
func keep(err error) error {
	w, _ := err.(*wrap)
	if w != nil {
		w.cause = nil
	}
	return err
}
