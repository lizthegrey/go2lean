// Package copyalias gives copy an alias of a part of a slice, or a part of one, and
// uses its count in an expression (issue #1452).
package copyalias

// Double copies the first n elements of a part behind themselves.
//
//lean:requires 0 <= i && i <= len(dst) && 0 <= n && n <= len(dst)-i
//lean:ensures len(dst) == len(old(dst))
func Double(dst []byte, i, n int) {
	part := dst[i:]
	copy(part[n:], part[:n])
}

// Shift moves the elements as memmove does. The place of part does not move with i.
//
//lean:requires len(dst) == 4
//lean:ensures dst[1] == old(dst[1]) && dst[2] == old(dst[1]) && dst[3] == old(dst[2])
func Shift(dst []byte) {
	i := 1
	part := dst[i:]
	i = 3
	copy(part[1:], part)
	_ = i
}

// Halves has two aliases.
//
//lean:requires len(a) == 4
//lean:ensures a[0] == old(a[0]) && a[2] == old(a[0]) && a[3] == old(a[1])
func Halves(a []int) {
	from := a[:2]
	to := a[2:]
	copy(to, from)
}

type S struct{ buf []byte }

// Field writes a part of a part of a field.
//
//lean:requires s != nil && len(s.buf) == 4 && len(src) == 1
//lean:ensures s != nil && len(s.buf) == 4 && s.buf[2] == src[0]
func Field(s *S, src []byte) {
	part := s.buf[1:]
	copy(part[1:], src)
}

// Direct has no alias.
//
//lean:requires len(dst) == 3
//lean:ensures len(dst) == 3
func Direct(dst []byte, s string) { copy(dst[1:][1:], s) }

// Count writes dst before it changes n.
//
//lean:requires len(dst) == 2 && len(src) == 1
//lean:ensures n == 1 && dst[0] == src[0] && dst[1] == old(dst[1])
func Count(dst, src []byte) (n uint) {
	n += uint(copy(dst[n:], src))
	return n
}

// Tally adds the count to an element.
//
//lean:requires len(dst) == 2 && len(src) == 1
//lean:ensures n == 4 && dst[0] == src[0] && dst[1] == old(dst[1])
func Tally(dst, src []byte) (n int) {
	a := [2]int{3, 5}
	a[0] += copy(dst, src)
	return a[0]
}

// Inner has a new variable dst for the bytes, and the copy writes the parameter.
//
//lean:requires len(dst) == 1 && len(src) == 1
//lean:ensures len(dst) == 1 && dst[0] == src[0] && n == 1
func Inner(dst, src []byte) (n int) {
	{
		dst, k := []byte{1, 2}, copy(dst, src)
		n = k
		_ = dst
	}
	return n
}

// First uses the count in a condition, which sees the write.
//
//lean:requires len(dst) == 1
//lean:ensures len(src) > 0 ==> r == src[0]
func First(dst, src []byte) (r byte) {
	if copy(dst, src) > 0 {
		r = dst[0]
	}
	return r
}

// Full panics for a bound past the length of a part with no upper bound.
//
//lean:requires len(a) == 4 && 0 <= n
//lean:on_panic n > 3
//lean:ensures n <= 3
func Full(a, b []byte, n int) {
	a = a[:len(a):len(a)]
	part := a[1:]
	copy(part[:n], b)
}

// Room has room behind part, so n > 1 is no panic.
//
//lean:requires len(a) == 4 && 0 <= n && n <= 1
//lean:ensures len(a) == 4
func Room(a, b []byte, n int) {
	a = a[:len(a):len(a)]
	part := a[1:2]
	copy(part[:n], b)
}
