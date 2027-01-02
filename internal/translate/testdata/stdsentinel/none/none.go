// Package none uses no error of the standard library: it translates.
package none

import (
	"errors"
	"fmt"
)

// ErrNone is an error of the package.
var ErrNone = errors.New("none")

//lean:ensures result != nil
func Wrap(n int) error { return fmt.Errorf("%d: %w", n, ErrNone) }
