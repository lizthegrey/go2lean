// Package trustedasmreadsshare gives one memory to a function in assembly as an
// argument that it only reads (//lean:reads) and as one that it writes.
package trustedasmreadsshare

// next writes dst.
//
//lean:trusted
//lean:reads src
//go:noescape
func next(src, dst []byte) (n int)

//lean:ensures true
func Same(a []byte) int { return next(a, a) }

//lean:requires 0 < len(a)
func Part(a []byte) int { return next(a[1:], a) }

type S struct{ b []byte }

//lean:requires s != nil
func (s *S) Field() int {
	t := s.b
	n := next(t, s.b)
	return n
}
