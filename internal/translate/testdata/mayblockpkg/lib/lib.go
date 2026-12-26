// Package lib has functions with //lean:may_block, for another package.
package lib

//lean:may_block
//lean:ensures result == 0
func Wait(n int) int {
	for n != 0 {
		n -= 2
	}
	return n
}

// Loop has a method that can block.
type Loop struct{ N int }

//lean:may_block
func (l Loop) Run() int { return Wait(l.N) }
