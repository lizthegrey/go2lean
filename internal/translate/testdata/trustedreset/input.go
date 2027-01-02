// Package trustedreset has a trusted function that puts its slice in a bytes.Reader, which
// keeps it (issue #1350), and some that only copy.
package trustedreset

import (
	"bytes"
	"strings"
)

//lean:trusted
//lean:requires r != nil
//lean:ensures r != nil
func keep(r *bytes.Reader, s []byte) { r.Reset(s) }

//lean:trusted
//lean:requires b != nil
//lean:ensures true
func write(b *bytes.Buffer, s []byte) { b.Write(s) }

//lean:trusted
//lean:requires b != nil
//lean:ensures true
func build(b *strings.Builder, s []byte) { b.Write(s) }

//lean:trusted
//lean:requires r != nil
//lean:ensures true
func read(r *bytes.Reader, s []byte) { r.ReadAt(s, 0); r.Seek(0, 0) }

//lean:requires r != nil && b != nil && c != nil
//lean:may_panic
//lean:ensures true
func F(r *bytes.Reader, b *bytes.Buffer, c *strings.Builder, s []byte) {
	keep(r, s)
	write(b, s)
	build(c, s)
	read(r, s)
}
