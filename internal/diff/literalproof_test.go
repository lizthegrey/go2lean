package diff

import "testing"

// The default proof of conditions about the elements of a slice literal and of a table
// (go_literal): the true contracts have one, and the false ones do not.
func TestLiteralProof(t *testing.T) {
	t.Parallel()
	badProofs(t, "literalproof", 8)
}
