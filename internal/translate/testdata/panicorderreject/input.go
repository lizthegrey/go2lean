// Package panicorderreject has operands that can panic before a call that need not return, in
// functions whose proof tolerates a panic. Go runs the call first (issue #1855).
package panicorderreject

import (
	"log"
	"os"
)

type P struct {
	n int
	s []int
}

//lean:heap
type N struct {
	next *N
	n    int
	s    []int
}

func (p P) Add(n int) int { return p.n + n }

func add(a, b int) int { return a + b }

//lean:requires false
func stop() int {
	os.Exit(8)
	return 1
}

// calls reaches stop.
//
//lean:requires false
func calls() int { return stop() }

//lean:requires false
func fatal() int {
	log.Fatal("no")
	return 1
}

// spin need not end if n is negative.
//
//lean:requires n >= 0
func spin(n int) int {
	//lean:decreases n
	//lean:invariant n >= 0
	for n != 0 {
		n--
	}
	return n
}

//lean:trusted
//lean:requires false
func trusted() int { return 1 }

// opaque reaches a function with no model of its body.
//
//lean:requires false
func opaque() int { return trusted() }

//lean:decreases n
//lean:requires n >= 0
func down(n int) int {
	if n == 0 {
		return 0
	}
	return down(n - 1)
}

// Recovers reads s[0] after the exit.
//
//lean:ensures r == 3
func Recovers(s []int) (r int) {
	//lean:ensures panicking() ==> r == 3
	//lean:ensures !panicking() ==> r == old(r)
	defer func() {
		if recover() != nil {
			r = 3
		}
	}()
	return add(s[0], stop())
}

//lean:on_panic true
func Receiver(p *P) int { return p.Add(stop()) }

//lean:on_panic true
func Operator(p *P) int { return p.n + calls() }

//lean:on_panic true
func Deref(p *int) int { return *p + fatal() }

//lean:on_panic true
func Divide(a, b int) int { return add(a/b, trusted()) }

//lean:may_panic
func Loop(s []int) int { return add(s[0], spin(-1)) }

//lean:on_panic true
func Literal(s []int) []int { return []int{s[0], stop()} }

//lean:on_panic true
func Fields(p *P) P { return P{n: p.n, s: []int{stop()}} }

//lean:on_panic true
func Values(p *P) (int, int) { return p.n, stop() }

//lean:on_panic true
func Assign(p *P) int {
	x, y := p.n, stop()
	return x + y
}

//lean:on_panic true
func Update(s []int) { s[0] += stop() }

//lean:on_panic true
func Index(p *P) int { return p.s[stop()] }

//lean:on_panic true
func Slice(p *P) int { return len(p.s[:stop()]) }

//lean:on_panic true
func FuncValue(s []int, f func() int) int { return s[0] + f() }

//lean:on_panic true
func Places(s, u []int) (x int) {
	s[u[0]], x = 1, stop()
	return x
}

// helper is accepted, and a function that tolerates a panic cannot use it.
//
//lean:requires false
func helper(s []int) int { return s[0] + stop() }

//lean:on_panic true
func Helper(s []int) int { return helper(s) }

//lean:on_panic true
func Opaque(p *P) int { return p.n + opaque() }

//lean:may_panic
func Recursive(p *P) int { return p.n + down(-1) }

//lean:on_panic true
func Spec(p *P) int {
	var x, y = p.n, stop()
	return x + y
}

//lean:on_panic true
func Node(p *N) { p.next.n = stop() }

//lean:on_panic true
func NodeElement(p *N) { p.next.s[0] = stop() }

// A wait is permitted, and //lean:on_panic does not permit an exit.
//
//lean:may_block
//lean:on_panic true
func Waits(s []int) int { return s[0] + stop() }

var limit = 3

func SetLimit(n int) { limit = n }

func global() int {
	n := 0
	//lean:decreases limit - i
	for i := 0; i < limit; i++ {
		n++
	}
	return n
}

func element(s []int) int {
	n := 0
	//lean:decreases s[0] - i
	for i := 0; i < s[0]; i++ {
		n++
	}
	return n
}

func grows() int {
	s := []int{1}
	//lean:decreases len(s) - i
	for i := 0; i < len(s); i++ {
		s = append(s, 1)
	}
	return len(s)
}

func address(k int) int {
	p := &k
	n := 0
	//lean:decreases 3 - i
	for i := 0; i < k; i++ {
		*p = k + 1
	}
	_ = p
	return n
}

func callee(k int) int {
	n := 0
	//lean:decreases 3 - i
	for i := 0; i < least(k); i++ {
		n++
	}
	return n
}

// least reads a variable that changes.
func least(k int) int { return min(k, limit) }

func sum(s []int) int {
	n := 0
	//lean:decreases 3 + s[0] - i
	for i := 0; i < 3+s[0]; i++ {
		n++
	}
	return n
}

type list []int

func (l *list) add() { *l = append(*l, 1) }

func named() int {
	l, n := list{1}, 0
	//lean:decreases len(l) - i
	for i := 0; i < len(l); i++ {
		l.add()
	}
	return n
}

//lean:on_panic true
func Global(s []int) int { return s[0] + global() }

//lean:on_panic true
func Callee(s []int) int { return s[0] + callee(2) }

//lean:on_panic true
func Sum(s []int) int { return s[0] + sum([]int{1}) }

//lean:on_panic true
func Element(s []int) int { return s[0] + element(s) }

//lean:on_panic true
func Grows(s []int) int { return s[0] + grows() }

//lean:on_panic true
func Address(s []int) int { return s[0] + address(1) }

//lean:on_panic true
func Named(s []int) int { return s[0] + named() }
