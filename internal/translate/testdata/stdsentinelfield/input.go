// Package stdsentinelfield puts an error variable of the standard library in memory that the
// caller gave. Nothing can write the error behind the variable, so the second name for it does no
// harm.
package stdsentinelfield

import (
	"errors"
	"io"
)

type state struct {
	n   int
	err error
}

//lean:requires s != nil
//lean:ensures s.err == io.EOF && s.n == old(s.n)
func (s *state) end() { s.err = io.EOF }

//lean:requires s != nil
//lean:ensures err == nil ==> s.err == nil
func (s *state) check(err error) {
	if errors.Is(err, io.EOF) {
		s.err = io.EOF
	} else {
		s.err = err
	}
}
