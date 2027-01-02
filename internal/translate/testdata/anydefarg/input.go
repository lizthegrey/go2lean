// Package anydefarg has contracts that give a value to an any, or nil to an interface, in a
// call of a Lean definition: Go converts the value, so the model puts it in the GoAny
// (issue #1747).
package anydefarg

import "errors"

type Kind int

type Box struct {
	Ok bool
	A  any
}

type Shape interface{ Area() int }

func (b Box) Area() int { return 1 }

var ErrX = errors.New("x")

//lean:def x = y
func same(x, y any) bool { return x == y }

//lean:def e.isSome = true
func fails(e error) bool { return e != nil }

//lean:def s = .nil
func noShape(s Shape) bool { return s == nil }

//lean:def x = x
func refl[T any](x T) bool { return true }

//lean:ensures same(result, nil)
func Nil() any { return nil }

//lean:ensures same(result, 1)
func Int() any { return 1 }

//lean:ensures same(result, "a")
func Str() any { return "a" }

//lean:ensures same(result, true)
func Bool() any { return true }

//lean:ensures same(result, k)
func Named(k Kind) any { return k }

//lean:ensures same(result, b)
func Struct(b Box) any { return b }

//lean:ensures same(result, b.Ok) && same(b.A, b.A)
func Field(b Box) any { return b.Ok }

//lean:ensures same(result, old(u))
func Old(u uint8) any { return u }

//lean:ensures same(result, err)
func Err(err error) any { return err }

//lean:requires same(ErrX, ErrX) && fails(ErrX)
func Sentinel() {}

//lean:ensures forall i int :: 0 <= i && i < 1 ==> same(result, i)
func Quant() any { return 0 }

//lean:requires !fails(nil) && noShape(nil) && refl(n)
func Others(n int) {}

// A type parameter is an any in a call with an any, and old(…) of a constant is the constant.

type G[T any] struct{ V T }

//lean:def x = y
func eq[T any](x, y T) bool { return true }

//lean:def g.V = x
func (g G[T]) has(x T) bool { return true }

//lean:ensures eq(result, nil) && !eq(1, result)
func GenericNil() any { return nil }

//lean:requires g.has(1) || g.has(nil)
func GenericMethod(g G[any]) {}

//lean:requires eq(n, 1) && eq(x, x)
func GenericInt[T any](n int, x T) {}

//lean:ensures same(result, old(true)) && !same(result, old(false)) && !same(result, old(1))
func OldConst() any { return true }
