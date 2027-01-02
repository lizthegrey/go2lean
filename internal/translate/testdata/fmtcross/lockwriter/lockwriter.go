// Package lockwriter has a writer that acquires a mutex (issue #1422).
package lockwriter

import "sync"

var mu sync.Mutex

// W has the mutex of the package.
type W struct{}

func (W) Write(b []byte) (int, error) { mu.Lock(); defer mu.Unlock(); return len(b), nil }
