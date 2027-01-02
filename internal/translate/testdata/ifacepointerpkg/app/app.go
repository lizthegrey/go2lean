// Package app has a type for an interface of another package. An interface holds only a struct of
// its own package in the model, so no call through lib.Bag runs these methods (issue #1566).
package app

import "example.com/ifacepointerpkg/lib"

var _ lib.Bag = (*List)(nil)

// List has values.
type List struct{ es []any }

// Add stores v.
func (l *List) Add(v any) { l.es = append(l.es, v) }

// Pair gives one pointer two times.
func (l *List) Pair() (*int, *int) {
	n := len(l.es)
	p := &n
	return p, p
}

// Use calls them.
func Use(n int) int {
	l := &List{}
	l.Add(n)
	p, q := l.Pair()
	return *p + *q
}
