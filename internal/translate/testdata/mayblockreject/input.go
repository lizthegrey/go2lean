// Package mayblockreject has uses of //lean:may_block that go2lean rejects
// (issue #1140).
package mayblockreject

import (
	"fmt"
	"sort"
)

//lean:may_block
func wait(n int) int {
	for n != 0 {
		n -= 2
	}
	return n
}

// The function has no directive, so its loop needs a measure.
//
//lean:ensures true
func NoDirective(n int) int {
	for n != 0 {
		n -= 2
	}
	return n
}

// A caller needs the directive.
//
//lean:ensures true
func Caller(n int) int { return wait(n) }

// Its error postcondition would hide that wait can block.
//
//lean:may_panic
func PanicCaller(n int) int { return wait(n) }

// A trusted function too.
//
//lean:trusted
//lean:ensures result == 0
func TrustedCaller(n int) int { return wait(n) }

// Nothing here can block.
//
//lean:may_block
func Idle(xs []int) int {
	sum := 0
	//lean:decreases len(xs) - i
	for i := 0; i < len(xs); i++ {
		sum++
	}
	for range xs {
		sum++
	}
	return sum
}

//lean:may_block
//lean:decreases n
func Recursive(n int) int {
	for n > 100 {
	}
	if n <= 0 {
		return 0
	}
	return Recursive(n - 1)
}

func apply(f func(int) int, n int) int { return f(n) }

//lean:may_block
func FuncValue(n int) int { return wait(1) + apply(wait, n) }

//lean:may_block
func FuncVar(n int) int {
	f := wait
	return f(n)
}

//lean:may_block
func CallInLiteral(n int) int {
	return apply(func(m int) int { return wait(m) }, n)
}

//lean:may_block
func LoopInLiteral(n int) int {
	return wait(n) + apply(func(m int) int {
		for m != 0 {
			m -= 2
		}
		return m
	}, n)
}

//lean:may_block
func Less(xs []int) {
	sort.Slice(xs, func(i, j int) bool { return wait(xs[i]) < xs[j] })
}

//lean:may_block
func Deferred(n int) int {
	defer wait(n)
	return n
}

//lean:may_block
func Go(n int) int {
	go wait(n)
	return n
}

type text struct{ n int }

// fmt calls String.
//
//lean:may_block
func (t text) String() string {
	for t.n != 0 {
	}
	return "x"
}

//lean:ensures true
func Print(t text) string { return fmt.Sprint(t) }

type failure struct{ n int }

//lean:may_block
func (e failure) Error() string {
	for e.n != 0 {
	}
	return "failure"
}

//lean:may_block
func (e failure) MarshalText() ([]byte, error) {
	for e.n != 0 {
	}
	return nil, nil
}

type runner interface{ run() int }

type loop struct{ n int }

//lean:may_block
func (l loop) run() int { return wait(l.n) }

type outer struct{ loop }

//lean:may_block
func ByInterface(r runner) int { return wait(1) + r.run() }

//lean:ensures true
func MethodValue(l loop) func() int { return l.run }

//lean:may_block
func MethodExpr(l loop) int { return wait(1) + apply2(loop.run, l) }

// The interface has a method that a type of the package gets from a field.
//
//lean:may_panic
func PanicInterface(r runner) int { return r.run() }

func apply2(f func(loop) int, l loop) int { return f(l) }

var start = wait(4)

//lean:ensures true
func Start() int { return start }

//lean:may_block
func init() {
	for {
	}
}

//lean:def
//lean:may_block
func def(n int) bool { return n > 0 }

//lean:ensures result == wait(n)
func InContract(n int) int { return 0 }

//lean:ensures def(result)
func InContract2(n int) int { return 1 }

//lean:ensures true
func OnLoop(n int) {
	//lean:may_block
	for n != 0 {
		n -= 2
	}
}

type stepper interface{ step() int }

type ptrLoop struct{ n int }

//lean:may_block
func (l *ptrLoop) step() int { return wait(l.n) }

//lean:may_block
func ByPointerMethod(s stepper) int { return wait(1) + s.step() }
