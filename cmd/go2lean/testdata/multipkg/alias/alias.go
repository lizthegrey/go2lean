// Package alias has error variables whose value is another sentinel (issue #784).
package alias

import (
	"errors"
	"io"

	"example.com/multipkg/sent"
)

var (
	ErrAlias = ErrOwn
	ErrOwn   = errors.New("own")
	ErrEOF   = io.EOF
	ErrEmpty = sent.ErrEmpty
)

//lean:ensures n == 0 ==> result == ErrAlias
func Get(n int) error {
	switch n {
	case 0:
		return ErrAlias
	case 1:
		return ErrEOF
	case 2:
		return ErrEmpty
	}
	return nil
}
