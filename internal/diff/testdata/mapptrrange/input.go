// Package mapptrrange gets a nil pointer from a range only: no code has m[k],
// so that the range alone must turn on the checks of a nil pointer (#928).
package mapptrrange

import "sync"

type node struct {
	mu sync.Mutex
	n  int
}

//lean:system
func RangeLockPanic() {
	m := map[int]*node{1: nil}
	for _, p := range m {
		p.mu.Lock()
	}
}
