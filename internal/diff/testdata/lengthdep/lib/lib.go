// Package lib has the lists and trees of package lengthdep.
package lib

// List is a list.
type List struct {
	Next *List
	K    int
}

// Tree has its children in a slice.
type Tree struct {
	Kids []*Tree
	K    int
}

// Node has its children in a slice of values.
type Node struct {
	Kids []Node
	K    int
}

// Chain is a generic list.
type Chain[T any] struct {
	Next *Chain[T]
	V    T
}

// Array has the name of the type of Lean for its field.
type Array struct {
	Kids []*Array
	K    int
}

// Row is a generic tree with a type parameter of that name.
type Row[Array any] struct {
	Kids []Row[Array]
	More *[]*Row[Array]
	V    Array
}
