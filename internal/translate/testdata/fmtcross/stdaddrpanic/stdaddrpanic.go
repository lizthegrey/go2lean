// Package stdaddrpanic gets the text of an error of the standard library with a net.Addr of
// package depaddrpanic (issue #826).
package stdaddrpanic

import "example.com/fmtcross/depaddrpanic"

//lean:trusted
func dial() error { return depaddrpanic.Dial() }

// Text panics in Go.
//
//lean:ensures true
func Text() string { return dial().Error() }
