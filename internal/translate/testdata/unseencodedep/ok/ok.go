// Package ok runs function values through another package of the program (issue #1151).
package ok

import "unseencodedep/lib"

//lean:heap
type P struct{ n int }

//lean:may_panic
//lean:ensures true
func run(p *P) int { n := p.n; return n + lib.Run(func() int { return 1 }) }

//lean:may_panic
//lean:ensures true
func result(p *P) int { h := lib.Add(2); n := p.n; return n + h() }
