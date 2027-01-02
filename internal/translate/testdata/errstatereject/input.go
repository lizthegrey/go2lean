package errstatereject

// The model has the text of an error, and the error that it wraps, as values.
// So Error and Unwrap cannot use the state of the package (issue #827).

var n = 1

type Writes struct{ m string }

func (e Writes) Error() string { n++; return e.m }

//lean:ensures result != nil
func MakeWrites() error { return Writes{"a"} }

type Reads struct{ m string }

func (e *Reads) Error() string {
	if n > 1 {
		return "b"
	}
	return e.m
}

//lean:ensures result != nil
func MakeReads() error { return &Reads{"a"} }

type Unwraps struct{ err error }

func (e Unwraps) Error() string { return "u" }

func (e Unwraps) Unwrap() error {
	if n > 1 {
		return nil
	}
	return e.err
}

//lean:ensures result != nil
func MakeUnwraps(err error) error { return Unwraps{err} }

//lean:heap
type Node struct{ v int }

var root *Node

//lean:ensures true
func SetRoot() { root = &Node{v: 2} }

type Heap struct{ m string }

func (e Heap) Error() string {
	if root != nil && root.v > 1 {
		return "b"
	}
	return e.m
}

//lean:ensures result != nil
func MakeHeap() error { return Heap{"a"} }
