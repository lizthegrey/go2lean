// Package plain has a node that no method reads.
package plain

//lean:heap
type Node struct{ V int }

// Plain has a node in a field of its own, and no method.
type Plain struct{ l *Node }

func New(v int) *Plain { return &Plain{&Node{V: v}} }

func Get(p *Plain) int { return p.l.V }
