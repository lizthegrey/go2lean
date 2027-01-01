package translate

import "testing"

func TestContractCmpAllowed(t *testing.T) {
	src := `package p

//lean:heap
type Node struct {
	Val int
}

type S struct{ N int }

//lean:heap
type FloatNode struct{ X float64 }

type WithFloatNode struct{ P *FloatNode }

//lean:ensures a == b
func StructHeapFloat(a, b WithFloatNode) bool { return a.P == b.P }

//lean:ensures a == b
func EmptyArrFloat(a, b [0]float64) bool { return true }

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

type Shape interface{ Area() int }

//lean:ensures a == nil || b != nil
func IfaceNil(a any, b Shape) bool { return a == nil }

//lean:ensures a == b
func EmptyArrIface(a, b [0]any) bool { return true }
`
	if _, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{}); err != nil {
		t.Fatalf("unexpected error for allowed contract comparisons: %v", err)
	}
}
