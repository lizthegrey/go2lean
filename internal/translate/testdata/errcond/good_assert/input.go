package errcond

type causer interface{ Cause() error }

type wrap struct{ cause error }

//lean:requires w != nil && w.cause != nil
func (w *wrap) Error() string { return "wrap" }

func (w *wrap) Cause() error { return w.cause }

//lean:requires err != nil
func Make(err error) error { return &wrap{err} }

// Cause calls the method through an interface of the package.
//
//lean:ensures true
func Cause(err error) error {
	c, ok := err.(causer)
	if !ok {
		return err
	}
	return c.Cause()
}

//lean:ensures true
func Inner(err error) error {
	w, ok := err.(*wrap)
	if !ok {
		return err
	}
	return w.cause
}
