// Package lib has another name for a pointer to a lock.
package lib

import "sync"

// M is a pointer to a lock.
type M = *sync.Mutex
