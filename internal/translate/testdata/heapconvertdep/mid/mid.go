// Package mid has a conversion that makes one name for a node, as far as it sees.
package mid

import "example.com/heapconvertdep/plain"

func Conv(p *plain.Plain) *plain.B { return (*plain.B)(p) }

//lean:ensures r == 1
func One() (r int) { return 1 }
