// Package heapanytrustedreject has //lean:trusted functions that get an any, also in a node,
// in a package with an any in a //lean:heap node (#1566).
package heapanytrustedreject

//lean:heap
type node struct {
	value any
	next  *node
}

type S struct{ n int }

// Plain has no any.
//
//lean:trusted
func Plain(s S) int { return s.n }

//lean:trusted
func Trusted(v any) {}

//lean:trusted
func TrustedNode(n *node) {}
