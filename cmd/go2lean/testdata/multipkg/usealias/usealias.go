// Package usealias uses the variables of package alias.
package usealias

import (
	"errors"
	"io"

	"example.com/multipkg/alias"
	"example.com/multipkg/sent"
)

//lean:ensures n == 0 ==> result
func IsOwn(n int) bool { return alias.Get(n) == alias.ErrOwn }

//lean:ensures result
func Same() bool {
	return errors.Is(alias.ErrEOF, io.EOF) && alias.ErrEmpty == sent.ErrEmpty && alias.ErrOwn == alias.ErrAlias
}

//lean:ensures !result
func Other() bool { return alias.ErrAlias == alias.ErrEOF || errors.Is(sent.ErrEmpty, alias.ErrEOF) }

//lean:ensures result == io.EOF && result != alias.ErrAlias
func Give() error { return alias.ErrEOF }

// Which has the same result in Go and in the model.
func Which(n int) (own, eof, empty bool) {
	err := alias.Get(n & 3)
	return err == alias.ErrAlias, err == alias.ErrEOF, errors.Is(err, alias.ErrEmpty)
}
