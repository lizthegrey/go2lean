// Package dep has types that package use has in its fields.
package dep

type Kind int

// Pt has the name of a type of package use.
type Pt struct {
	X Kind
	n int
}

func New(n int) Pt { return Pt{Kind(n), n} }
