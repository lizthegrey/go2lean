// Package errorder has error types whose methods make errors of types that come later in the
// file. Lean needs the later type first (issue #1679).
package errorder

type Outer struct{ n int }

func (e Outer) Error() string { return "outer" }

func (e Outer) Unwrap() error { return middle(e.n) }

func middle(n int) error { return &Middle{n} }

type Middle struct{ n int }

//lean:requires e != nil
func (e *Middle) Error() string { return text(Leaf{e.n}) }

//lean:requires e != nil
func (e *Middle) Unwrap() error { return Leaf{e.n} }

type Leaf struct{ n int }

// Error calls text, which names Leaf: text comes before it.
func (e Leaf) Error() string { return text(e) }

func text(e Leaf) string {
	if e.n == 0 {
		return "zero"
	}
	return Code("leaf").Error()
}

type Code string

func (c Code) Error() string { return string(c) }

//lean:ensures result != nil
func Make() error { return Outer{1} }
