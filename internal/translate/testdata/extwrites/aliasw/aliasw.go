// Package aliasw uses the variables of package alias, and writes some.
package aliasw

import (
	"example.com/extwrites/alias"
	"example.com/extwrites/aliassrc"
)

func init() {
	aliassrc.ErrW = &alias.E{N: 2}
	alias.ErrWritten = nil
	alias.ErrPtrAlias.(*alias.E).N = 3
}

func All() []error {
	return []error{alias.ErrOwn, alias.ErrAlias, alias.ErrChain, alias.ErrEOF, alias.ErrDep, alias.ErrPtr, alias.ErrPtrAlias,
		alias.ErrDepW, alias.ErrSetAlias, alias.ErrWritten, alias.ErrStd, alias.ErrAny.(error)}
}
