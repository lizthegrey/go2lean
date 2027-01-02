// Package unseenresultproof calls function values that can read and write the state. The default
// proof of a function whose name starts with Bad must fail, and each other one must build
// (TestUnseenResultProof).
package unseenresultproof

//lean:heap
type Node struct{ N int }

//lean:heap
type item[T any] struct {
	v    T
	next *item[T]
}

var calls int

//lean:requires n != nil
//lean:requires forall a int :: returns(f(a))
//lean:ensures result == 7
func Good(n *Node, f func(int) int) int {
	f(n.N)
	n.N = 7
	return n.N
}

//lean:requires forall a, b int :: returns(f(a, b))
//lean:ensures result ==> x < 10
func GoodLocal(x int, f func(a, b int) bool) bool {
	calls++
	y := x
	return f(x, 1) && y < 10
}

// BadField keeps a field over the call.
//
//lean:requires n != nil
//lean:requires forall a int :: returns(f(a))
//lean:ensures result == old(n.N)
func BadField(n *Node, f func(int) int) int {
	f(1)
	return n.N
}

// BadState keeps a variable of the package over the call.
//
//lean:requires forall a int :: returns(f(a))
//lean:ensures result == 5
func BadState(f func(int) int) int {
	calls = 5
	f(1)
	return calls
}

// BadTwice takes two results to be the same.
//
//lean:requires forall a int :: returns(f(a))
//lean:ensures result
func BadTwice(f func(int) int) bool {
	calls++
	a := f(1)
	b := f(1)
	return a == b
}

// BadResult takes the result to be that of f in the contract.
//
//lean:requires forall a int :: returns(f(a))
//lean:ensures result == f(1)
func BadResult(f func(int) int) int {
	calls++
	return f(1)
}

// BadPanic does not say that f returns.
//
//lean:ensures true
func BadPanic(f func(int) int) int {
	calls++
	return f(1)
}

// run has the heap of the generic type alone.
//
//lean:requires forall a int :: returns(f(a))
func run[T any](p *item[T], f func(int) int) int {
	if p == nil {
		return 0
	}
	p.next = nil
	return f(1)
}

// BadGeneric keeps a variable of the package over the call of run.
//
//lean:requires forall a int :: returns(f(a))
//lean:ensures result == 5
func BadGeneric(p *item[int], f func(int) int) int {
	calls = 5
	run(p, f)
	return calls
}

func text[T any](p *item[T], err error) int {
	if p == nil || err == nil {
		return 0
	}
	return len(err.Error())
}

// BadGenericError is the same with a method of the caller.
//
//lean:ensures result == 5
func BadGenericError(p *item[int], err error) int {
	calls = 5
	text(p, err)
	return calls
}

//lean:requires forall a int :: returns(f(a))
func run2[T any](p *item[T], f func(int) int) int { return run(p, f) }

// BadGenericTwo has one more generic function between.
//
//lean:requires forall a int :: returns(f(a))
//lean:ensures result == 5
func BadGenericTwo(p *item[int], f func(int) int) int {
	calls = 5
	run2(p, f)
	return calls
}
