// Package depsink has a Write that keeps its argument (issue #911).
package depsink

type sink struct{ b []byte }

func (s *sink) Write(b []byte) (int, error) { s.b = b; return len(b), nil }

// Kept gives what it keeps.
func (s *sink) Kept() []byte { return s.b }

// New gives a new one.
func New() *sink { return &sink{} }

// Put keeps its argument too.
func (s *sink) Put(b []byte) { s.b = b }

// Copies has a Put that copies its argument.
type Copies struct{ B []byte }

// Put copies b.
func (c *Copies) Put(b []byte) { c.B = append([]byte(nil), b...) }

// Skip has a Put that does nothing.
type Skip struct{}

// Put does nothing.
func (Skip) Put(b []byte) {}
