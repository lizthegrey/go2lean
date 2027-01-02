package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires e != nil
//lean:ensures true
func mk(e error) error { return &w{e, "x"} }

type T struct{ f func(int) bool }

//lean:may_panic
//lean:ensures true
func (t T) Get(e error) error {
	if e == nil || t.f(1) {
		return nil
	}
	return mk(e)
}
