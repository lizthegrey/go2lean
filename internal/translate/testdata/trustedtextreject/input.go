// Package trustedtextreject has //lean:trusted functions that give the memory of a
// parameter back as a string, a string as bytes, or memory with another type
// through reflect or a conversion (issue #1205). Each one is an error.
package trustedtextreject

import (
	"flag"
	"fmt"
	"reflect"
	"regexp"
	"strconv"
	"strings"
	"time"
	"unsafe"
)

type S struct{ n uint64 }

type Item struct{ n uint64 }

// A string that unsafe makes has the bytes of the slice (issue #1205).
//
//lean:trusted
func Text(b []byte) string { return unsafe.String(&b[0], len(b)) }

//lean:trusted
func TextCast(b []byte) string { return *(*string)(unsafe.Pointer(&b)) }

//lean:trusted
func TextHeader(b []byte) (s string) {
	h := (*reflect.StringHeader)(unsafe.Pointer(&s))
	h.Data, h.Len = uintptr(unsafe.Pointer(&b[0])), len(b)
	return
}

//lean:trusted
func TextPart(b []byte) string { return strings.TrimSpace(unsafe.String(&b[0], len(b))) }

type Named struct{ s string }

//lean:trusted
func TextIn(b []byte, n *Named) { n.s = unsafe.String(&b[0], len(b)) }

//lean:trusted
func TextKey(b []byte, m map[string]int) { m[unsafe.String(&b[0], len(b))] = 1 }

//lean:trusted
func TextPanic(b []byte) (s string) {
	defer func() { x := recover().([]byte); s = unsafe.String(&x[0], len(x)) }()
	panic(b)
}

//lean:trusted
func Bytes(s string) []byte { return unsafe.Slice(unsafe.StringData(s), len(s)) }

//lean:trusted
func BytesCast(s string) []byte { return *(*[]byte)(unsafe.Pointer(&s)) }

// An address from reflect says nothing of the type (issue #1205).
//
//lean:trusted
func Reflect(s *S) []byte {
	v := reflect.ValueOf(&s.n)
	return unsafe.Slice((*byte)(v.UnsafePointer()), 8)
}

//lean:trusted
func ReflectNumber(s *S) []byte {
	return unsafe.Slice((*byte)(unsafe.Pointer(reflect.ValueOf(&s.n).Pointer())), 8)
}

// Item has the fields of S, so Go converts a pointer without unsafe.
//
//lean:trusted
func Convert(s *S) *Item { return (*Item)(s) }

//lean:trusted
func ReflectConvert(s *S) *Item {
	return reflect.ValueOf(s).Convert(reflect.TypeOf((*Item)(nil))).Interface().(*Item)
}

// The caller of a function literal gets the pointer.
//
//lean:trusted
func Literal(b []byte) string {
	f := func() *string { return (*string)(unsafe.Pointer(&b)) }
	return *f()
}

//lean:trusted
func LiteralNamed(b []byte) string {
	f := func() (p *string) { p = (*string)(unsafe.Pointer(&b)); return }
	return *f()
}

// The memory gets its new type after go2lean lost it.
//
//lean:trusted
func LiteralLater(b []byte) string {
	f := func() unsafe.Pointer { return unsafe.Pointer(&b) }
	return *(*string)(f())
}

//lean:trusted
func LiteralText(b []byte) string {
	f := func() string { return unsafe.String(&b[0], len(b)) }
	return f()
}

//lean:trusted
func Bare(b []byte) (s string) {
	s = unsafe.String(&b[0], len(b))
	return
}

//lean:trusted
func Switch(b []byte) string {
	var x any = unsafe.String(&b[0], len(b))
	switch s := x.(type) {
	case string:
		return s
	}
	return ""
}

// These functions of strconv give a part of the string, and Errorf keeps a format
// with no verb.
//
//lean:trusted
func Unquote(b []byte) string {
	s, _ := strconv.Unquote(unsafe.String(&b[0], len(b)))
	return s
}

//lean:trusted
func QuotedPrefix(b []byte) string {
	s, _ := strconv.QuotedPrefix(unsafe.String(&b[0], len(b)))
	return s
}

//lean:trusted
func UnquoteChar(b []byte) string {
	_, _, s, _ := strconv.UnquoteChar(unsafe.String(&b[0], len(b)), 0)
	return s
}

//lean:trusted
func Errorf(b []byte) string { return fmt.Errorf(unsafe.String(&b[0], len(b))).Error() }

type Raw []byte

func (b Raw) String() string { return unsafe.String(&b[0], len(b)) }

// Method calls the String method of the package through an interface.
//
//lean:trusted
func Method(b []byte) string {
	var s fmt.Stringer = Raw(b)
	return s.String()
}

// Pattern gives a value that keeps the string, and String gives it back.
//
//lean:trusted
func Pattern(b []byte) *regexp.Regexp {
	return regexp.MustCompile(unsafe.String(&b[0], len(b)))
}

//lean:trusted
func Zone(b []byte) time.Time {
	return time.Unix(0, 0).In(time.FixedZone(unsafe.String(&b[0], len(b)), 0))
}

// Set writes the Regexp of the caller, which then keeps the string.
//
//lean:trusted
//lean:requires re != nil
func Set(b []byte, re *regexp.Regexp) {
	n := regexp.MustCompile(unsafe.String(&b[0], len(b)))
	*n, *re = *re, *n
}

func set(re *regexp.Regexp, s string) { *re = *regexp.MustCompile(s) }

// TextVar writes re with UnmarshalText (issue #1297).
//
//lean:trusted
func TextVar(b []byte, re *regexp.Regexp) {
	flag.NewFlagSet("f", flag.ContinueOnError).TextVar(re, "n", regexp.MustCompile(unsafe.String(&b[0], len(b))), "u")
}

// SetIn does it in a function of the package.
//
//lean:trusted
//lean:requires re != nil
func SetIn(b []byte, re *regexp.Regexp) {
	q := re
	set(q, unsafe.String(&b[0], len(b)))
}
