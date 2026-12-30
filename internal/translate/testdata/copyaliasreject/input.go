// Package copyaliasreject has the uses of copy with an alias, and of its count, that
// go2lean rejects (issue #1452).
package copyaliasreject

// Moved: d has new memory while part names the old one.
func Moved(e []byte) byte {
	d := make([]byte, 4)
	part := d[1:]
	d = make([]byte, 4)
	copy(part[1:], e)
	return d[2]
}

// Grown: the append can move the elements.
func Grown(e []byte) byte {
	d := make([]byte, 4)
	part := d[1:]
	d = append(d, 1)
	copy(part[1:], e)
	return d[2]
}

type S struct{ buf []byte }

// Second: x sees the write.
func Second(s *S, e []byte) byte {
	x := s.buf
	part := s.buf[1:]
	copy(part[1:], e)
	return x[2]
}

// Value: the caller sees the write.
func Value(s S, e []byte) { copy(s.buf[1:][1:], e) }

// Rows: the elements have a second name after the copy.
func Rows(a [][]byte) {
	part := a[1:]
	copy(part[1:], part[:1])
}

// Max has a third bound.
func Max(a, b []byte) {
	part := a[1:]
	copy(part[1:2:2], b)
}

// Deep is a part of a part of a part.
func Deep(a, b []byte) { copy(a[1:][1:][1:], b) }

// Memory: the elements hold memory.
func Memory(d, e [][]byte) { copy(d[1:][1:], e) }

// Third is a part with a third bound.
func Third(d, e []byte) { copy(d[1:][1:2:2], e) }

// Capped is a part of a part with a third bound.
func Capped(d, e []byte) { copy(d[1:3:3][1:], e) }

// Reused: the caller keeps its slice, and := assigns d (issue #1458).
func Reused(d, s []byte) int {
	d, n := nil, copy(d, s)
	return len(d) + n
}

func set(p []byte) { p[0] = 1 }

// Call: only copy takes a part of a part.
func Call(a []byte) { set(a[1:][1:]) }

var table = []byte{1, 2, 3, 4}

// Global writes a variable of the package.
func Global(e []byte) byte {
	copy(table[1:][1:], e)
	return table[2]
}

// Beside reads what the copy writes.
func Beside(dst, src []byte) byte { return dst[0] + byte(copy(dst, src)) }

// Sometimes does not always copy.
func Sometimes(dst, src []byte, b bool) bool { return b && copy(dst, src) > 0 }

// Loop copies at each pass.
func Loop(dst, src []byte) {
	for copy(dst, src) > 3 {
		return
	}
}

// Target has the copy in a target.
func Target(a, b []byte) { a[copy(b, a)] = 1 }

// Lit has it in a function literal.
func Lit(src []byte) int {
	f := func(b []byte) int {
		c := make([]byte, 4)
		return int(uint8(copy(c, b)))
	}
	return f(src)
}
