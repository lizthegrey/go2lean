// Package lib has an interface for other packages.
package lib

type Q interface {
	Add(n int)
	Len() int
}
