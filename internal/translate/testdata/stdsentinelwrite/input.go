// Package stdsentinelwrite changes an error variable of the standard library
// (issue #1184).
package stdsentinelwrite

import (
	"fmt"
	"io"
)

func set() { (io.EOF) = nil }

//lean:ensures !result
func IsNil() bool { return io.EOF == nil }

//lean:ensures !result
func IsNilHex() bool { return io.ErrShortWrite == nil }

// Read can give io.EOF.
//
//lean:ensures true
func Read(r io.Reader, p []byte) error {
	_, err := r.Read(p)
	return err
}

//lean:ensures true
func Print() { fmt.Println("no error of the model") }

// Text is trusted, so the proofs take its contract as it is.
//
//lean:trusted
//lean:ensures result != nil
func Text() error { return io.EOF }
