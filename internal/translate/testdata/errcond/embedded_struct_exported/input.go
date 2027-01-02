package errcond

type W struct {
	error
	n int
}

//lean:requires err != nil
func Text(err error) string { return err.Error() }

//lean:requires err != nil
func Wrap(err error) error { return &W{err, 1} }
