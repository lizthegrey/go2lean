// Package stdsentinelfieldreject puts an error variable of the program in memory that the caller
// gave. The program can write the struct behind the variable.
package stdsentinelfieldreject

type failure struct{ code int }

func (f *failure) Error() string { return "failure" }

var errFailure error = &failure{1}

type state struct{ err error }

//lean:requires s != nil
//lean:ensures s.err != nil
func (s *state) fail() { s.err = errFailure }
