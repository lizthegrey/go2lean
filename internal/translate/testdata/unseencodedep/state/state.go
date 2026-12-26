// Package state imports a package with state: a function value that go2lean does not see
// can write it too, so the heap of this package has a view of it (issue #1151).
package state

import "unseencodedep/store"

//lean:heap
type P struct{ n int }

//lean:trusted
//lean:ensures true
func unseen(p *P, f func() int) int { return f() + p.n }

//lean:trusted
//lean:ensures true
func known(p *P) int { return p.n + store.Max }
