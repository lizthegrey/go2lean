package errcond

type W struct{ Cause error }

//lean:requires w != nil && w.Cause != nil
func (w *W) Error() string { return w.Cause.Error() }

//lean:requires err != nil
func Text(err error) string { return err.Error() }
