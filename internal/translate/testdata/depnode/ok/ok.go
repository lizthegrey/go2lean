// Package ok holds values of another package that have a node in them, and reads no node
// (issue #1785).
package ok

import "example.com/depnode/lib"

//lean:may_panic
//lean:ensures result == l.Len
func Len(l lib.List) int { lib.Bump(); return l.Len }

func Other(e lib.Embeds) int { return e.X }

// Trusted writes a node in its body, which is not in the model.
//
//lean:trusted
func Trusted() int { n := lib.New(1); n.V = 3; return n.V }
