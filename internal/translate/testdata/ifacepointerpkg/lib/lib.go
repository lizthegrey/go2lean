// Package lib has an interface.
package lib

// Bag has values.
type Bag interface {
	Add(v any)
	Pair() (*int, *int)
}
