package diff

import "testing"

// Recursions into the children of a tree, which are in a slice, with length(t) as the measure
// (issue #1566): the true contracts have the default proof, and the false ones do not.
func TestLengthKids(t *testing.T) {
	t.Parallel()
	badProofs(t, "lengthkids", 3)
}

// The same for structs of another package, where the function of length(p) is in the model of that
// package, and for a struct and a type parameter with the name Array (issue #1955).
func TestLengthDep(t *testing.T) {
	t.Parallel()
	badProofs(t, "lengthdep", 2, "lengthdep/lib")
}
