package diff

import "testing"

// The default proof of writes to nodes that can be one node (go_heap_cases): the true contracts
// have one, and the false ones, which forget that, do not.
func TestHeapProof(t *testing.T) {
	t.Parallel()
	badProofs(t, "heapproof", 6)
}
