// Package farok has a //lean:heap type with other fields.
package farok

import "example.com/heapconvertdep/mid"

//lean:heap
type a struct{ s string }

//lean:requires p != nil
//lean:ensures r == 1
func f(p *a) (r int) {
	p.s = "a"
	return mid.One()
}
