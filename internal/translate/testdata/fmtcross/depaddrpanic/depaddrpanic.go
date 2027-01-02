// Package depaddrpanic has a net.Addr whose String can panic (issue #826).
package depaddrpanic

import "net"

type addr struct{ s []string }

func (addr) Network() string { return "" }

func (a addr) String() string { return a.s[0] }

// Dial fails.
func Dial() error { return &net.OpError{Op: "dial", Addr: addr{}, Err: net.ErrClosed} }
