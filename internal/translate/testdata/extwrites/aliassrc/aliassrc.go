// Package aliassrc has the sentinels that package alias names.
package aliassrc

import "errors"

// ErrD is a sentinel that no package writes.
var ErrD = errors.New("d")

// ErrW is written by package aliasw.
var ErrW = errors.New("w")
