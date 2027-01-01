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

//lean:requires e != nil
//lean:ensures true
func G(e error) error { return mk(e) }

//lean:may_panic
//lean:ensures true
func two(f func(int) bool) error {
	if !f(1) {
		return nil
	}
	if !f(1) {
		return &w{nil, "x"}
	}
	return nil
}

func Mk() error {
	c := make(chan int)
	close(c)
	<-c
	n := 0
	return two(func(int) bool { n++; return n == 1 })
}

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
