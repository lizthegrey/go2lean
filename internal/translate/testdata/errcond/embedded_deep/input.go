package errcond

type w struct {
	error
	n int
}

//lean:requires err != nil
func Text(err error) string { return err.Error() }

type deep struct{ *w }

//lean:requires err != nil
func Wrap(err error) error { return deep{&w{err, 1}} }
