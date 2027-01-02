// Package alias has error variables whose value is another error variable (issue #784). Package
// aliasw uses each of them. One that names a sentinel is a constant; the others can hold
// memory, or name a variable that changes. It has no contracts, so gen of it alone is
// strict: each of those is an error.
package alias

import (
	"errors"
	"io"
	"io/fs"

	"example.com/extwrites/aliassrc"
)

// ErrOwn is a sentinel, and ErrAlias and ErrChain are the same error.
var (
	ErrChain = ErrAlias
	ErrAlias = ErrOwn
	ErrOwn   = errors.New("own")
)

// ErrEOF and ErrDep are sentinels of other packages.
var ErrEOF, ErrDep = io.EOF, aliassrc.ErrD

// E is an error type with a pointer receiver.
type E struct{ N int }

func (e *E) Error() string { return "e" }

// ErrPtr is a pointer, and ErrPtrAlias is the same pointer.
var ErrPtr error = &E{N: 1}

var ErrPtrAlias = ErrPtr

// ErrDepW names a variable that package aliasw writes, perhaps before this package reads it.
var ErrDepW = aliassrc.ErrW

// errSet changes, perhaps before Go reads it for ErrSetAlias.
var errSet = errors.New("set")

func Set(e error) { errSet = e }

var ErrSetAlias = errSet

// ErrWritten is written by package aliasw.
var ErrWritten = ErrOwn

// ErrStd is a variable that the model has no sentinel for.
var ErrStd = fs.SkipDir

var ErrAny any = io.EOF

func Get(n int) error {
	if n == 0 {
		return ErrChain
	}
	return ErrDep
}
