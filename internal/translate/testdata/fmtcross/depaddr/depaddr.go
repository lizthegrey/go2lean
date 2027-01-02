// Package depaddr has a net.Addr whose String changes a variable (issue #826).
package depaddr

import "net"

// N counts the calls of String.
var N int

type addr struct{}

func (addr) Network() string { return "" }

func (addr) String() string { N++; return "" }

// Dial fails.
func Dial() error { return &net.OpError{Op: "dial", Addr: addr{}, Err: net.ErrClosed} }
