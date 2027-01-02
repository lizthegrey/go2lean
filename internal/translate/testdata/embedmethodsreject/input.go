// Package embedmethodsreject has embedded types whose methods have no wrapper.
package embedmethodsreject

import "bytes"

// other has the fields of wrap, and its methods.
type wrap struct{ error }

type other wrap

type point struct{ n int }

//lean:requires p != nil && p.n > 0
func (p *point) Get() int { return p.n }

// A method with a condition.
type cond struct{ *point }

type loud struct{ n int }

//lean:may_panic
func (l *loud) Get() int { panic("loud") }

// A method that can panic.
type panics struct{ *loud }

// A type that holds itself.
type self struct {
	*self
	n int
}

func (s *self) Get() int { return 1 }

// A type of another package.
type buf struct{ *bytes.Buffer }

// An interface other than error.
type getter interface{ Get() int }

type iface struct{ getter }

//lean:ensures true
func Use(o other, c cond, p panics, s self, b buf, i iface) int {
	return c.Get() + p.Get() + s.Get() + i.Get()
}
