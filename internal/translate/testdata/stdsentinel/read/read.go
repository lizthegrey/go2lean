// Package read has no name of an error variable, but a read at the end gives
// io.EOF, which another package of the module changes.
package read

import "strings"

//lean:ensures result
func Fails() bool {
	r := strings.NewReader("")
	_, err := r.ReadByte()
	return err != nil
}

// Upper gives no error: it is right in each program.
//
//lean:ensures result == strings.ToUpper(s)
func Upper(s string) string { return strings.ToUpper(s) }
