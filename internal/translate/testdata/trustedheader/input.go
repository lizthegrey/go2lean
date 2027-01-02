// Package trustedheader has //lean:trusted functions that show the pointer or the capacity of a
// slice that they get, which the model does not have (issue #1076). They are in GoIO: two calls
// with arguments that are equal in the model can differ. The functions after Own are not.
package trustedheader

import (
	"bytes"
	"reflect"
	"unsafe"
)

//lean:trusted
func Pointer(s []int) bool { return *(*unsafe.Pointer)(unsafe.Pointer(&s)) == nil }

//lean:trusted
func Capacity(s []int) int { return (*[3]int)(unsafe.Pointer(&s))[2] }

//lean:trusted
func Header(s []int) int { return (*reflect.SliceHeader)(unsafe.Pointer(&s)).Cap }

//lean:trusted
func Struct(s []int) bool {
	type header struct {
		p    unsafe.Pointer
		n, c int
	}
	return (*header)(unsafe.Pointer(&s)).p == nil
}

//lean:trusted
func Variable(s []int) bool {
	p := unsafe.Pointer(&s)
	return *(*unsafe.Pointer)(p) == nil
}

type box struct{ s []int }

//lean:trusted
func Field(b box) bool { return *(*unsafe.Pointer)(unsafe.Pointer(&b)) == nil }

//lean:trusted
func Param(s *[]int) bool { return *(*unsafe.Pointer)(unsafe.Pointer(s)) == nil }

//lean:trusted
func Text(s []byte) bool {
	x := unsafe.String(unsafe.SliceData(s), len(s))
	return *(*unsafe.Pointer)(unsafe.Pointer(&x)) == nil
}

//lean:trusted
func Recover(s []byte) (n int) {
	defer func() { recover() }()
	return len(s[:2])
}

//lean:trusted
func Max(s []byte) int { return len(s[0:2:3]) }

//lean:trusted
func Row(s [][]byte) int { return len(s[0][:2]) }

func head(s []byte, n int) int { return len(s[:n]) }

//lean:trusted
func Helper(s []byte, n int) int { return head(s, n) }

// Read is of issue #1530: it reads elements that the model does not have.
//
//lean:trusted
func Read(b *box) (n int) {
	for _, x := range b.s[:2] {
		n += x
	}
	return n
}

// Set changes the bound that its contract names.
//
//lean:trusted
//lean:requires b != nil && k <= len(b.s)
func Set(b *box, k int) int { k++; return len(b.s[:k]) }

// SetField changes the slice that its contract names.
//
//lean:trusted
//lean:requires b != nil && k <= len(b.s)
func SetField(b *box, k int) int { b.s = nil; return len(b.s[:k]) }

// SetAll changes it through the pointer.
//
//lean:trusted
//lean:requires b != nil && k <= len(b.s)
func SetAll(b *box, k int) int { *b = box{}; return len(b.s[:k]) }

// Other has a condition that says something else.
//
//lean:trusted
//lean:requires k < 5 || 0 <= k && k <= len(b.s)
func Other(b box, k int) int { return len(b.s[:k]) }

// Call calls Bound, and nothing proves the condition there.
//
//lean:trusted
func Call(b *box) int { return Bound(b, 1, 2) }

// Negated has a condition that says the opposite.
//
//lean:trusted
//lean:requires false == (k >= 0 && k <= len(b.s) && k >= 0)
func Negated(b box, k int) int { return len(b.s[:k]) }

//lean:trusted
func Expression(b *bytes.Buffer) int { return (*bytes.Buffer).Cap(b) }

//lean:trusted
func Value(b *bytes.Buffer) int { f := b.Cap; return f() }

//lean:trusted
func Interface(b *bytes.Buffer) int { var i interface{ Cap() int } = b; return i.Cap() }

//lean:trusted
func Add(b *late) int { return *(*int)(unsafe.Add(unsafe.Pointer(&b.n), 24)) }

//lean:trusted
func Again(b *late) int {
	p := (*int)(unsafe.Pointer(b))
	return *(*int)(unsafe.Add(unsafe.Pointer(p), 24))
}

//lean:trusted
func Address(p *int) bool { return *(*uintptr)(unsafe.Pointer(&p)) == 0 }

//lean:trusted
func Byte(p *int) byte { return (*[8]byte)(unsafe.Pointer(&p))[0] }

//lean:trusted
func Other64(s string) bool { return (*[2]uint64)(unsafe.Pointer(&s))[0] == 0 }

type pair struct {
	n int
	p *int
	m int
}

type numbers struct{ a, b, c int }

//lean:trusted
func Middle(b pair) bool { return (*numbers)(unsafe.Pointer(&b)).b == 0 }

//lean:trusted
func Loop(b *late) (n int) {
	for i := 0; i < 32; i += 8 {
		n += *(*int)(unsafe.Add(unsafe.Pointer(b), i))
	}
	return n
}

//lean:trusted
func Buffer(b *bytes.Buffer) int { return b.Cap() }

//lean:trusted
func After(b late) bool {
	type header struct {
		n    int
		p    unsafe.Pointer
		l, c int
	}
	return (*header)(unsafe.Pointer(&b)).p == nil
}

type resizer interface{ size() int }

type part struct{ s []byte }

//lean:trusted
func (p part) size() int { return len(p.s[:2]) }

// Size calls it.
func Size(r resizer) int { return 0 }

//lean:trusted
func Own(n int) int {
	s := make([]byte, 8)
	return head(s, n) + (*reflect.SliceHeader)(unsafe.Pointer(&s)).Cap
}

//lean:trusted
func Len(s []int) int { return (*reflect.SliceHeader)(unsafe.Pointer(&s)).Len + len(s[:len(s)]) }

//lean:trusted
func Convert(s []byte) int { return len(*(*string)(unsafe.Pointer(&s))) }

type box2 struct{ s []int }

//lean:trusted
func Same(b box) int { return len((*box2)(unsafe.Pointer(&b)).s) }

type late struct {
	n int
	s []int
}

//lean:trusted
func Before(b late) int { return *(*int)(unsafe.Pointer(&b)) }

//lean:trusted
func Full(b *box, k int) (n int) {
	for _, x := range b.s[:k:len(b.s)] {
		n += x
	}
	return n
}

//lean:trusted
//lean:requires b != nil && 0 <= j && j <= k && k <= len(b.s)
func Bound(b *box, j, k int) (n int) {
	for _, x := range b.s[j:k] {
		n += x
	}
	return n
}

//lean:trusted
//lean:requires 0 <= k && k <= len(s)
func BoundSlice(s []int, k int) int { return len(s[:k]) }

//lean:trusted
//lean:requires len(s) >= k && (0 <= k)
func BoundTurned(s []int, k int) int { return len(s[:k]) }

//lean:trusted
func Last(b pair) bool { return (*numbers)(unsafe.Pointer(&b)).c == 0 }

//lean:trusted
func First(b *late) int { p := (*int)(unsafe.Pointer(b)); return *p }

//lean:trusted
func Length(b *late) int { return *(*int)(unsafe.Add(unsafe.Pointer(&b.n), 16)) }

//lean:trusted
func Float(f float64) uint64 { return *(*uint64)(unsafe.Pointer(&f)) }

//lean:trusted
func Element(b []byte) uint32 { return *(*uint32)(unsafe.Pointer(&b[0])) }

//lean:trusted
func Retyped(p *int) int { return **(**int)(unsafe.Pointer(&p)) }

//lean:trusted
func Low(b *late) byte { return unsafe.Slice((*byte)(unsafe.Pointer(&b.n)), 8)[0] }
