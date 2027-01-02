// Package statenet calls the Error of an error of the library, which calls the String of a
// value in it. The state can change in the model of each function (issue #1721).
package statenet

import (
	"io"
	"net"

	"example.com/neverprints/handnet"
)

var N int

type Addr struct{}

func (Addr) Network() string { return "" }

func (Addr) String() string { N++; return "" }

//lean:trusted
//lean:ensures true
func Net() { _ = handnet.MkNet(Addr{}).Error() }

//lean:trusted
//lean:ensures true
func NetIn() { _ = handnet.MkNetIn(Addr{}).Err.Error() }

// The same with no other package.
//
//lean:trusted
//lean:ensures true
func NetHere() {
	var e error = &net.OpError{Op: "dial", Addr: Addr{}, Err: io.EOF}
	_ = e.Error()
}

//lean:trusted
//lean:ensures true
func NetValue() {
	e := error(&net.OpError{Op: "dial", Addr: Addr{}, Err: io.EOF})
	f := e.Error
	_ = f()
}
