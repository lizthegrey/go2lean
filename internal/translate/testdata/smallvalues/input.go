// Package smallvalues has string(x) of small integers, functions of unicode as
// values, and %s of a []byte.
package smallvalues

import (
	"bytes"
	"fmt"
	"strings"
	"unicode"
)

func Byte(b byte) string { return string(b) }

func Int8(b int8) string { return string(b) }

func Int16(b int16) string { return string(b) }

func Uint16(b uint16) string { return string(b) }

//lean:ensures result == "A"
func Letter() string {
	b := byte('A')
	return string(b)
}

func TrimRight(s string) string { return strings.TrimRightFunc(s, unicode.IsSpace) }

func TrimBytes(b []byte) int { return len(bytes.TrimLeftFunc(b, unicode.IsSpace)) }

func Index(s string) int { return strings.IndexFunc(s, unicode.IsUpper) }

func Upper(s string) string { return strings.Map(unicode.ToUpper, s) }

func Variable(r rune, up bool) bool {
	f := unicode.IsLower
	if up {
		f = unicode.IsUpper
	}
	return f(r)
}

func Error(b []byte) string {
	err := fmt.Errorf("bad value %s", b)
	return err.Error()
}

func Sprint(b []byte, n int) string { return fmt.Sprintf("%s=%d", b, n) }

// Width has a text that the model does not know.
func Width(b []byte) string { return fmt.Sprintf("%5s", b) }
