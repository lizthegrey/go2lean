// Package trustedasmreadsvalue uses a function with a //lean:reads line where the model
// can lose the error of a call that breaks its requires lines.
package trustedasmreadsvalue

//lean:trusted
//lean:reads src
//lean:requires 0 <= i && i <= len(src)
//go:noescape
func next(src []byte, i int) (n int)

//lean:may_panic
//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func Value(src []byte) int {
	f := next
	return f(src, -1)
}

func helper(src []byte) int { return next(src, -1) }

//lean:may_panic
//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func Literal(src []byte) int {
	f := func() int { return helper(src) }
	return f()
}
