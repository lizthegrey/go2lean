// Package mutextrusted uses a mutex that go2lean cannot follow in a function
// whose body is not translated (issue #972).
package mutextrusted

import "sync"

type S struct {
	mu sync.Mutex
	n  int
}

// Trusted does not return if it is wrong, so its contract can be true.
//
//lean:trusted
func Trusted(s *S) int {
	t := *s
	at(s).mu.Lock()
	return t.n
}

func at(s *S) *S { return s }
