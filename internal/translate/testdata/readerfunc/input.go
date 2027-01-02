package readerfunc

import "io"

// A function value can append to a slice that its argument reaches. An
// io.Reader is opaque and reaches none in the model, so a reader with a second
// name can be its argument, as an io.Writer can (testdata/multiwriter).

//lean:may_panic
func Nested(in io.Reader, wrap func(io.Reader) io.Reader, read func(io.Reader) int) int {
	return read(wrap(in))
}

//lean:may_panic
func Var(in io.Reader, wrap func(io.Reader) io.Reader, read func(io.Reader) int) int {
	in = wrap(in)
	return read(in)
}
