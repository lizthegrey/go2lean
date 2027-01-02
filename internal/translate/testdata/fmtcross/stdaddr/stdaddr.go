// Package stdaddr prints an error of the standard library with a net.Addr of package depaddr
// (issue #826).
package stdaddr

import (
	"fmt"

	"example.com/fmtcross/depaddr"
)

//lean:trusted
func dial() error { return depaddr.Dial() }

// Print prints it.
//
//lean:may_panic
func Print() { fmt.Println(dial()) }

// Text gives its text.
//
//lean:ensures true
func Text() string { return dial().Error() }
