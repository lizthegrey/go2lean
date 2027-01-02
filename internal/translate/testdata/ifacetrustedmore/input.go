// Package ifacetrustedmore has //lean:trusted functions that give a value with no case to
// a function with a contract through another interface, a method of an interface or a
// function value (issue #1768).
package ifacetrustedmore

type K struct{}

func (K) Do() int { return 1 }

type L []int

func (l L) Do() int { return 2 }

// The value goes to IOther first, and through a third one in Far.
type IOther interface{ Do() int }

type IThird interface{ Do() int }

type IVia interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FVia(d IVia) int { return d.Do() }

//lean:trusted
//lean:ensures true
func Far() int {
	var t IThird = L{1}
	var e IOther = t
	return FVia(e)
}

// A method of an interface runs one with a contract.
type IMethod interface{ Do() int }

type runner interface{ Run(d IMethod) int }

type W struct{}

//lean:requires d != nil
//lean:ensures result == 1
func (W) Run(d IMethod) int { return d.Do() }

//lean:trusted
//lean:ensures true
func Method() int {
	var r runner = W{}
	return r.Run(L{1})
}

// A function value.
type IValue interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FValue(d IValue) int { return d.Do() }

//lean:trusted
//lean:ensures true
func Value() int {
	fs := []func(IValue) int{FValue}
	return fs[0](L{1})
}

// A method expression: the value is the receiver, and runs its own method.
type IExpr interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FExpr(d IExpr) int { return d.Do() }

//lean:trusted
//lean:ensures true
func Expr() int { return IExpr.Do(L{1}) }

// The body uses this one alone: it is no error.
type IAlone interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FAlone(d IAlone) int { return d.Do() }

//lean:trusted
//lean:ensures true
func Alone() int {
	var e IAloneToo = L{1}
	return e.Do() + FAlone(K{})
}

type IAloneToo interface{ Do() int }
