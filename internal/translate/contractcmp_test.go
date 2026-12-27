package translate

import "testing"

func TestContractCmpAllowed(t *testing.T) {
	src := `package p

//lean:heap
type Node struct {
	Val int
}

type S struct{ N int }

type WithHeapPtr struct{ P *Node }

//lean:ensures p == nil || p != nil
func NilCheck(p *S) bool { return p == nil }

//lean:ensures p == q || p != q
func HeapPtrs(p, q *Node) bool { return p == q }

//lean:ensures a == b
func StructHeapPtr(a, b WithHeapPtr) bool { return a == b }

//lean:ensures a == b
func EmptyArrPtr(a, b [0]*S) bool { return true }

//lean:ensures a == b
func GenericComparable[K comparable](a, b K) bool { return a == b }
`
	if _, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{}); err != nil {
		t.Fatalf("unexpected error for allowed contract comparisons: %v", err)
	}
}
