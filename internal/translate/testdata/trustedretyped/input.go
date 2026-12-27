// Package trustedretyped has //lean:trusted functions that use unsafe and give
// back no memory with another type.
package trustedretyped

import (
	"os"
	"regexp"
	"strconv"
	"strings"
	"time"
	"unsafe"
)

type S struct {
	b []byte
	n uint64
}

// Same gives the bytes of s.b with the type that they have.
//
//lean:trusted
//lean:requires s != nil && 0 < len(s.b)
func (s *S) Same() []byte { return unsafe.Slice((*byte)(unsafe.Pointer(&s.b[0])), len(s.b)) }

//lean:trusted
//lean:requires s != nil
func (s *S) Data() []byte { return unsafe.Slice(unsafe.SliceData(s.b), len(s.b)) }

// Load reads the memory with another type, and gives a number.
//
//lean:trusted
//lean:requires 8 <= len(b)
func Load(b []byte) uint64 { return *(*uint64)(unsafe.Pointer(&b[0])) }

//lean:trusted
//lean:requires s != nil
func (s *S) Low() byte { return unsafe.Slice((*byte)(unsafe.Pointer(&s.n)), 8)[0] }

// Fill writes the memory with another type.
//
//lean:trusted
//lean:requires s != nil
func (s *S) Fill() { *(*uint32)(unsafe.Pointer(&s.n)) = 1 }

// Copy gives new memory.
//
//lean:trusted
//lean:requires s != nil
func (s *S) Copy() []byte {
	return append([]byte(nil), unsafe.Slice((*byte)(unsafe.Pointer(&s.n)), 8)...)
}

// Number only reads a string with the memory of b.
//
//lean:trusted
//lean:requires 0 < len(b)
func Number(b []byte) (int, error) { return strconv.Atoi(unsafe.String(&b[0], len(b))) }

//lean:trusted
//lean:requires 0 < len(b)
func Find(b []byte, m map[string]string) string { return m[unsafe.String(&b[0], len(b))] }

// Clone gives a string with new memory.
//
//lean:trusted
//lean:requires 0 < len(b)
func Clone(b []byte) string { return strings.Clone(unsafe.String(&b[0], len(b))) }

// Sum only reads the bytes of a string.
//
//lean:trusted
func Sum(s string) (n int) {
	for _, c := range unsafe.Slice(unsafe.StringData(s), len(s)) {
		n += int(c)
	}
	return n
}

// Match gives the string to a method of a Regexp, which does not keep it.
//
//lean:trusted
func Match(re *regexp.Regexp, b []byte) bool {
	return re.MatchString(unsafe.String(unsafe.SliceData(b), len(b)))
}

//lean:trusted
func Write(f *os.File, b []byte) int {
	n, _ := f.WriteString(unsafe.String(unsafe.SliceData(b), len(b)))
	return n
}

type Clock struct{ t time.Time }

func (c Clock) shows(layout, want string) bool {
	t := c.t
	return t.Format(layout) == want
}

// Shows does it in a method of the package, with the time in a field.
//
//lean:trusted
func Shows(c Clock, b []byte) bool {
	return c.shows(unsafe.String(unsafe.SliceData(b), len(b)), "12")
}
