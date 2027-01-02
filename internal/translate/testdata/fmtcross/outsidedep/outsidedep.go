// Package outsidedep gives an error of a caller to package depoutside (issue #1161): the state is
// unknown after a call of Text, and after Error of what Same gives.
package outsidedep

import (
	"errors"

	"example.com/fmtcross/depoutside"
)

var count int

func Reset() { count = 0 }

func Text(e error) string { count = 1; return depoutside.Text(e) }

func Same(e error) string { count = 1; return depoutside.Same(e).Error() }

func OkLen(es []error) int { count = 1; return depoutside.Len(es) }

func OkText() string { count = 1; return depoutside.Text(errors.New("a")) }

func Make(e error) string { count = 1; return depoutside.Make(e).Text() }
