// Package use runs function values through another package of the program (issue #1151).
package use

import "unseencodedep/lib"

//lean:heap
type P struct{ n int }

//lean:may_panic
//lean:ensures true
func run(p *P, f func() int) int { return p.n + lib.Run(f) }

//lean:may_panic
//lean:ensures true
func method(p *P, s lib.S) int { return p.n + s.Do() }

//lean:may_panic
//lean:ensures true
func result(p *P, f func() int) int { h := lib.Same(f); return p.n + h() }
