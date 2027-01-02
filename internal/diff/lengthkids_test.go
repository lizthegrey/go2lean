package diff

import "testing"

// Recursions into the children of a tree, which are in a slice, with length(t) as the measure
// (issue #1566): the true contracts have the default proof, and the false ones do not.
func TestLengthKids(t *testing.T) {
	t.Parallel()
	badProofs(t, "lengthkids", 3)
}
