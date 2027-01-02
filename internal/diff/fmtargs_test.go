package diff

import "testing"

// A proof knows nothing of the text of fmt.Sprintf(format, args...) (issue
// #1630): the proof of each function Bad… fails, and no other.
func TestFmtArgsProof(t *testing.T) {
	t.Parallel()
	badProofs(t, "fmtargsproof", 3)
}
