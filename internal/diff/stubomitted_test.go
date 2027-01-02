package diff

import "testing"

// The proof stub has no line about a field that the model leaves out (issue #1886): the true
// contracts have their default proof.
func TestStubOmitted(t *testing.T) {
	t.Parallel()
	badProofs(t, "stubomitted", 1)
}
