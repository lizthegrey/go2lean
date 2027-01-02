// Package heapgenerictrustedreject has the errors for a generic //lean:heap type that need a
// contract (#1566): in a package with one, a function with none is left out.
package heapgenerictrustedreject

//lean:heap
type node[T any] struct {
	value T
	next  *node[T]
}

type List[T any] struct{ head *node[T] }

var total int

//lean:requires l.head != nil
func (l List[T]) Top() T { return l.head.value }

//lean:trusted
//lean:ensures true
func Trusted[T any](l List[T]) T { return l.head.value }

//lean:trusted
//lean:ensures true
func TrustedUser(l List[int]) int { return l.Top() }

//lean:def (Heap.at! h l.head).next = none
func one[T any](l List[T]) bool { return true }

// The contract does not know the store of the node.
//
//lean:requires l.head != nil
//lean:ensures r == l.head.value
func Read(l List[int]) (r int) { return l.Top() }

//lean:requires l.head != nil && *l.head == *l.head
func Deref(l List[int]) int { return l.Top() }

//lean:requires l.head != nil
//lean:ensures one(l)
func Def(l List[int]) int { return l.Top() }
