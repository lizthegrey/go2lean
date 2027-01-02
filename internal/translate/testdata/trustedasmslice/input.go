// Package trustedasmslice has functions in assembly that get pointers to the
// first elements of slices (//lean:slice).
package trustedasmslice

type pair struct{ pos, n int32 }

// find writes out.
//
//lean:trusted
//lean:slice src, out
//lean:requires 0 < len(src) && room == len(out)
//lean:ensures len(src) == len(old(src)) && len(out) == len(old(out)) && 0 <= n && n <= len(out)
//go:noescape
func find(src *byte, table *[16]uint16, out *pair, room int) (n int)

// clean has two parameters with one type, and one of them is a pointer to a
// byte.
//
//lean:trusted
//lean:slice dst
//lean:ensures len(dst) == len(old(dst)) && last != nil
//go:noescape
func clean(dst, last *byte)

type state struct {
	table [16]uint16
	buf   []byte
}

// Find calls find as the value of an assignment, and in a branch.
//
//lean:requires s != nil && 0 < len(src) && 0 < len(out)
//lean:ensures 0 <= result && result <= len(out)
func (s *state) Find(src []byte, out []pair) int {
	n := 0
	switch {
	case len(src) > 8:
		n = find(&src[0], &s.table, &out[0], len(out))
	}
	return n
}

// Return calls find as the value of a return.
//
//lean:requires table != nil && 0 < len(src) && 0 < len(out)
//lean:ensures 0 <= result && result <= len(out)
func Return(src []byte, table *[16]uint16, out []pair) int {
	return find(&src[0], table, &out[0], len(out))
}

// Clean calls clean as a statement, with a field.
//
//lean:requires s != nil && 0 < len(s.buf)
func (s *state) Clean() {
	var last byte
	clean(&s.buf[0], &last)
}
