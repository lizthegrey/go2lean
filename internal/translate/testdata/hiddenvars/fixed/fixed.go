// Package fixed has variables that nothing changes.
package fixed

import (
	"errors"
	"regexp"
)

var (
	Limit   = 3
	ErrFull = errors.New("full")
	word    = regexp.MustCompile("^[a-z]+$")
)

func Full(n int) bool { return n >= Limit && ErrFull != nil }

func Word(s string) bool { return word.MatchString(s) }
