// Package errorfsentinelreject has package-level errors of fmt.Errorf that are
// not sentinels: each has an argument that is not a constant of a basic type,
// or a verb whose text or structure is not fixed.
package errorfsentinelreject

import (
	"errors"
	"fmt"
)

type level int

func (level) String() string { return "level" }

const high level = 3

var n = 5

var errBase = errors.New("base")

var ErrWrap = fmt.Errorf("wrap: %w", errBase)

var ErrVar = fmt.Errorf("n is %d", n)

var ErrNamed = fmt.Errorf("at %v", high)

var ErrQuote = fmt.Errorf("bad %q", "x")

var ErrWidth = fmt.Errorf("bad %5d", 1)

var ErrFloat = fmt.Errorf("bad %v", 1.5)

var ErrVerb = fmt.Errorf("bad %d", "x")

var ErrBool = fmt.Errorf("bad %d", true)

var ErrMissing = fmt.Errorf("bad %d")

var ErrExtra = fmt.Errorf("bad", 1)

var ErrEnd = fmt.Errorf("bad %")

//lean:ensures true
func All() []error {
	return []error{ErrWrap, ErrVar, ErrNamed, ErrQuote, ErrWidth, ErrFloat, ErrVerb, ErrBool, ErrMissing, ErrExtra, ErrEnd}
}
