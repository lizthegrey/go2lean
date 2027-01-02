// Package ok converts pointers to the one //lean:heap type with these fields.
package ok

import "example.com/heapconvertdep/lib"

type mine lib.Only

func F(p *mine) *lib.Only { return (*lib.Only)(p) }

func G(p *lib.Only) *mine { return (*mine)(p) }

//lean:ensures r == 1
func One() (r int) { return 1 }
