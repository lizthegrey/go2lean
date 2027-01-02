package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:ensures (result == nil) == (e == nil)
func Wrap(e error) error {
	if e == nil {
		return nil
	}
	return &w{e, "x"}
}

func Mk() error { c := make(chan int); close(c); <-c; return Wrap(nil) }

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
