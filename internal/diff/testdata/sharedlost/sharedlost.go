// Package sharedlost reads memory that a recovered panic lost in the model
// (issue #2041). Its name starts as the placeholder of a shared variable does,
// which has the value that Go gives: a lost place does not.
package sharedlost

type T struct {
	b []int
	n int
}

// Put writes t before it can panic, so the model does not know t after it.
func Put(t *T, y int) (z int) {
	defer func() {
		if recover() != nil {
			z = y
		}
	}()
	t.b[0] = 5
	t.n = 7
	return t.b[y&3]
}

// Index panics in the model if Put panicked: t.b has no elements there.
func Index(y int) int {
	t := &T{b: []int{1, 2}}
	Put(t, y)
	return t.b[0]
}

// Number returns 0 in the model if Put panicked, and 7 in Go.
func Number(y int) int {
	t := &T{b: []int{1, 2}}
	Put(t, y)
	return t.n
}

// Result uses only the result of Put, which is the same in Go and the model.
func Result(y int) int {
	t := &T{b: []int{1, 2}}
	return Put(t, y)
}
