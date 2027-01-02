// Package plain has a //lean:heap type and a type with the same fields and no mark.
package plain

type Plain struct{ N int }

//lean:heap
type B struct{ N int }

//lean:requires p != nil
//lean:ensures r == 1
func Set(p *B) (r int) {
	p.N = 1
	return p.N
}
