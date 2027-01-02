// Package aliasok uses the variables of package alias that name a sentinel: each has the
// identity of the sentinel.
package aliasok

import (
	"errors"
	"io"

	"example.com/extwrites/alias"
	"example.com/extwrites/aliassrc"
)

//lean:ensures result == (n == 0)
func IsOwn(n int) bool { return errors.Is(alias.Get(n), alias.ErrOwn) }

//lean:ensures result == (n != 0)
func IsDep(n int) bool { return alias.Get(n) == aliassrc.ErrD }

//lean:ensures result
func Same() bool {
	return errors.Is(alias.ErrEOF, io.EOF) && alias.ErrDep == aliassrc.ErrD && alias.ErrOwn == alias.ErrChain
}

//lean:ensures !result
func Other() bool { return alias.ErrChain == alias.ErrEOF || errors.Is(io.EOF, alias.ErrDep) }

//lean:ensures result == alias.ErrAlias && result == alias.ErrOwn && result != alias.ErrEOF
func Give() error { return alias.ErrOwn }
