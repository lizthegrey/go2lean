package translate

import (
	"strings"
	"testing"
)

// TestTrustedPastLen has bodies of trusted functions, and tells if each can use memory of b
// after its length, which a longer slice of the caller has (issue #1516).
func TestTrustedPastLen(t *testing.T) {
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		{"copy(b[:4], \"9999\")", true},
		{"copy(b[1:4], \"999\")", true},
		{"clear(b[:4])", true},
		{"b = b[:4]; b[3] = 9", true},
		{"c := b[:4]; c[3] = 9", true},
		{"c := b; c = c[:4]; c[3] = 9", true},
		{"set(b[:4])", true},
		{"cut(b)[3] = 9", true},
		{"slices.Reverse(b[:4])", true},
		{"binary.LittleEndian.PutUint32(b[:4], 9)", true},
		{"s := struct{ b []byte }{b}; s.b[:4][3] = 9", true},
		{"m := map[int][]byte{0: b}; m[0][:4][3] = 9", true},
		{"b[:4:4][3] = 9", true},
		{"b[:n:n][0] = 9", true},
		{"b[:n:cap(b)][0] = 9", true},
		{"b[:len(b)+1][0] = 9", true},
		{"b[:len(b)-n][0] = 9", true},
		{"b[:len(b)- -1][0] = 9", true},
		{"b[:max(4, len(b))][0] = 9", true},
		{"c := b[1:]; c[:len(b)][0] = 9", true},
		{"x := len(b); x++; b[:x][0] = 9", true},
		{"x := len(b); x += 1; b[:x][0] = 9", true},
		{"x := len(b); b = b[:1:len(b)]; b[:x][0] = 9", true},
		{"x := 0; if n > 1 { x = n }; b[:x][0] = 9", true},
		{"x := 0; set(b); inc(&x); b[:x][0] = 9", true},
		{"for i := range n { b[:i][0] = 9 }", true},
		// A read: the model of a function gives two calls the same result.
		{"println(b[:4][3])", true},
		{"println(slices.Index(b[:4], 1))", true},
		// Functions of the library that write up to the capacity.
		{"bytes.NewBuffer(b).WriteString(\"999\")", true},
		{"w := bytes.NewBuffer(b[:0]); w.WriteString(\"9999\")", true},
		{"s := bufio.NewScanner(strings.NewReader(\"9999999\")); s.Buffer(b, 100); s.Scan()", true},
		{"slices.Insert(b, 0, 9)", true},
		{"slices.AppendSeq(b, slices.Values([]byte{9, 9, 9}))", true},
		{"slices.AppendSeq(b[:0:len(b)], slices.Values([]byte{9, 9, 9}))", false},
		{"f := slices.AppendSeq[[]byte]; f(b, slices.Values([]byte{9}))", true},
		{"regexp.MustCompile(\"a\").Expand(b, []byte(\"999\"), []byte(\"a\"), []int{0, 1})", true},
		{"regexp.MustCompile(\"a\").ExpandString(b, \"999\", \"a\", []int{0, 1})", true},
		{"regexp.MustCompile(\"a\").Expand(nil, b, []byte(\"a\"), []int{0, 1})", false},
		{"time.Time{}.AppendFormat(b, \"2006\")", true},
		{"slices.Replace(b, 0, 1, 9, 9)", true},
		{"var x cipher.AEAD; x.Seal(b, nil, nil, nil)", true},
		{"reflect.ValueOf(b).Slice(0, 4).Index(3).SetUint(9)", true},
		{"reflect.Append(reflect.ValueOf(b), reflect.ValueOf(byte(9)))", true},
		{"reflect.ValueOf(&b).Elem().SetLen(4); b[3] = 9", true},
		// Function literals.
		{"func(c []byte) { c[:4][3] = 9 }(b)", true},
		{"f := func(c []byte) { c[:4][3] = 9 }; f(b)", true},
		{"var f func([]byte); f = func(c []byte) { _ = append(c, 9) }; f(b)", true},
		{"f := func(c []byte) []byte { return c }; _ = append(f(b), 9)", true},
		{"_ = append(func(c []byte) []byte { return c }(b), 9)", true},
		{"f := func(c []byte) {}; f = grow; f(b)", true},
		{"f := cut; f(b)[3] = 9", true},
		{"f := same; _ = append(f(b), 9)", true},
		{"f := func(c []byte) {}; f, n = two(); f(b)", true},
		{"func(f func([]byte)) { if n > 0 { f = func([]byte) {} }; f(b) }(grow)", true},
		{"f := bytes.TrimSpace; _ = append(f(b), 9)", true},
		{"f := (*bufio.Scanner).Buffer; f(new(bufio.Scanner), b, 9)", true},
		{"var x interface{ Sum([]byte) []byte }; f := x.Sum; f(b)", true},
		{"var x interface{ Sum([]byte) []byte }; x.Sum(b)", true},
		{"var x encoding.BinaryAppender; x.AppendBinary(b)", true},

		{"copy(b, \"9999\")", false},
		{"copy(b[1:], \"999\")", false},
		{"copy(b[:4:len(b)], \"9999\")", false},
		{"b[:n:len(b)][0] = 9", false},
		{"c := b[:len(b)]; c[0] = 9", false},
		{"b[:len(b)-1][0] = 9", false},
		{"b[:len(b)/2][0] = 9", false},
		{"b[:min(n, len(b))][0] = 9", false},
		{"c := b[:min(n, len(b))]; c[0] = 9", false},
		{"x := min(4, len(b)); b[:x][0] = 9", false},
		{"for i := range b { clear(b[:i]) }", false},
		{"w := bytes.NewBuffer(b[:0:len(b)]); w.WriteString(\"9999\")", false},
		{"println(len(b[:4]))", false},
		{"println(string(b[:0]))", false},
		{"f := func(c []byte) { c[0] = 9 }; f(b)", false},
		{"f := set; f(b)", false},
		{"f := json.Marshal; s, _ := f(b); println(len(s))", false},
		{"f := func(c []byte) int { return len(c) }; println(f(b))", false},
		{"slices.SortFunc(b, func(x, y byte) int { return int(x) - int(y) })", false},
		{"var a [8]byte; copy(a[:4], b)", false},
		{"c := make([]byte, 1, 8); copy(c[:4], b)", false},
	} {
		src := `package p

import (
	"bufio"
	"bytes"
	"crypto/cipher"
	"encoding"
	"encoding/binary"
	"encoding/json"
	"reflect"
	"regexp"
	"slices"
	"strings"
	"time"
)

var (
	_ regexp.Regexp
	_ time.Time
	_ bufio.Scanner
	_ bytes.Buffer
	_ cipher.AEAD
	_ encoding.TextMarshaler
	_ = binary.LittleEndian
	_ json.Number
	_ reflect.Kind
	_ = slices.Index[[]byte]
	_ strings.Reader
)

//lean:trusted
//lean:ensures true
func T(b []byte, n int) { ` + tc.code + ` }

//lean:trusted
func set(b []byte) { b[0] = 9 }

//lean:trusted
func cut(b []byte) []byte { return b[:4] }

//lean:trusted
func grow(b []byte) { _ = b[:4:9] }

//lean:trusted
func same(b []byte) []byte { return b }

func two() (func([]byte), int) { return grow, 0 }

func inc(x *int) { *x++ }
`
		t.Run(tc.code, func(t *testing.T) {
			t.Parallel()
			_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
			if got := err != nil && strings.Contains(err.Error(), "function T can append to its parameter b, or use memory after its length"); got != tc.bad {
				t.Errorf("%s\n\terror = %v, want an error of issue #1516: %v", tc.code, err, tc.bad)
			}
		})
	}
}
