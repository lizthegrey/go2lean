package diff

import "testing"

// The text of an error in a contract is the text that the code gets, and it
// says nothing of nil: the proof of each function Bad… fails, and no other.
func TestErrTextProof(t *testing.T) {
	t.Parallel()
	badProofs(t, "errtextproof", 4)
}
