package errcond

import "fmt"

type w struct {
	cause error
	msg   string
}

//lean:requires w != nil && w.cause != nil
func (w *w) Error() string { return w.cause.Error() }

//lean:requires err != nil
func Text(err error) string { return err.Error() }

//lean:requires e != nil
func F(e error) string { return fmt.Sprint(&w{e, "x"}) }
