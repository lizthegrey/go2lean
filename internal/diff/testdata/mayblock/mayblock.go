// Package mayblock has functions with //lean:may_block (issue #1140), for
// run-diff: the calls that end agree, and those that do not are unknown.
package mayblock

// Down does not end for an odd n: the model stops at its bound, and Go does
// not run.
//
//lean:may_block
func Down(n int8) int8 {
	k := int64(n)
	for k != 0 {
		k -= 2
	}
	return int8(k)
}

// Div can panic too.
//
//lean:may_block
//lean:may_panic
func Div(a, b int) int {
	n := 0
	for a/b > 1 {
		a = a / b
		n++
	}
	return n
}

// Calls calls a function that can block.
//
//lean:may_block
func Calls(n int8) int { return int(Down(n)) + 1 }

var last int

// Steps changes the state of the package: after a call that the model
// stopped, both sides start from the state at the start.
//
//lean:may_block
func Steps(n int8) int {
	last++
	for n == -128 {
	}
	return last
}
