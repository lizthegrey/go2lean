package errcond

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires err != nil
func Text(err error) string { return err.Error() }

type texter interface{ Error() string }

//lean:requires e != nil
func F(e error) texter { return &w{e, "x"} }
