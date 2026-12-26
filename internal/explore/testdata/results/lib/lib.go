// Package lib has the types of results in another package.
package lib

// Ref is a pointer with another name.
type Ref = *int

// P is a struct.
type P struct{ X, Y int }

// Arr is an array.
type Arr [2]int

// C is a channel.
type C chan int
