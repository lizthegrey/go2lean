package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires e != nil
//lean:ensures result != nil
func Wrap(e error) error { return &w{e, "x"} }

//lean:requires e != nil
//lean:ensures true
func H(e error) error { return Wrap(e) }

func Mk() error { c := make(chan int); close(c); <-c; return H(nil) }

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
