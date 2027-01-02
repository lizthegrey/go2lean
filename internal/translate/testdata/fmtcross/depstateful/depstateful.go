// Package depstateful gives functions with a state, and has no model of them (issue #1077).
package depstateful

// C is a counter.
type C struct{ n int }

func (c *C) Inc() int { c.n++; return c.n }

func Counter() func() int { n := 0; return func() int { n++; return n } }

func Via() func() int { return Counter() }

func One() func() int { return func() int { return 1 } }

// Hook has a state.
var Hook = Counter()

// H holds a function.
type H struct{ F func() int }

// Call calls it.
func (h H) Call() int { return h.F() }

// Held has one with a state.
var Held = H{Counter()}

func (h *H) Set() { h.F = Counter() }
