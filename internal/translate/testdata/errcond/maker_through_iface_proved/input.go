package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

type b struct{ e error }

//lean:requires x.e != nil
//lean:ensures true
func (x b) mk() error { return &w{x.e, "x"} }

type mker interface{ mk() error }

//lean:requires m != nil
//lean:ensures true
func G(m mker) error { return m.mk() }

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
