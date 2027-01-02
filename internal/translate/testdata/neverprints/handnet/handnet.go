// Package handnet gives a value back in an error of the library.
package handnet

import (
	"io"
	"net"
)

// MkNet gives an error of the library, whose Error calls the String of a (issue #1721).
//
//lean:trusted
func MkNet(a net.Addr) error { return &net.OpError{Op: "dial", Addr: a, Err: io.EOF} }

type E struct{ Err error }

//lean:trusted
func MkNetIn(a net.Addr) E { return E{MkNet(a)} }
