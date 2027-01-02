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

type T struct{ p, q *b }

//lean:ensures true
func (t *T) MarshalJSON() ([]byte, error) {
	if t == nil || t.p == nil || t.q == nil || t.p.e == nil {
		return nil, nil
	}
	t.q.e = nil
	return nil, mk(t.p.e)
}
