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

type b struct{ e error }

//lean:ensures true
func (p *b) Two(q *b) error {
	if p == nil || q == nil || p.e == nil {
		return nil
	}
	q.e = nil
	return mk(p.e)
}

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
