// Package anyuse gives an any to other packages and takes one from them (issue #1618).
package anyuse

import (
	"errors"
	"fmt"

	dep "example.com/multipkg/anydep"
	dep2 "example.com/multipkg/anysame/anydep"
)

type Kind int

type P struct {
	X int
	K dep.Kind
}

type S struct{ A int }

func (s S) String() string { return "s" }

type E struct{ A int }

func (e E) Error() string { return "e" }

func Nil() bool         { return dep.IsNil(nil) }
func NilErr() bool      { var e error; return dep.IsNil(e) }
func Int() bool         { return dep.IsInt(1) }
func IntK() bool        { return dep.IsInt(dep.Kind(1)) }
func MyK() bool         { return dep.IsKind(Kind(1)) }
func DepK() bool        { return dep.IsKind(dep.Kind(1)) }
func StrS() bool        { return dep.IsStringer(S{1}) }
func StrP() bool        { return dep.IsStringer(P{1, 1}) }
func StrI() bool        { return dep.IsStringer(1) }
func ErrE() bool        { return dep.IsErr(E{1}) }
func ErrN() bool        { return dep.IsErr(errors.New("x")) }
func ErrS() bool        { return dep.IsErr(S{1}) }
func W1() int           { return dep.Which(P{1, 1}) }
func W2() int           { return dep.Which(dep.P{1, 1}) }
func W3() int           { return dep.Which(S{1}) }
func W4() int           { return dep.Which(E{1}) }
func Same1() bool       { return dep2.IsP(dep.P{1, 1}) }
func Same2() bool       { return dep2.IsP(dep2.P{1, 1}) }
func Same3() bool       { return dep2.IsP(P{1, 1}) }
func IsKind(n int) bool { _, ok := dep.Give(n).(dep.Kind); return ok }

func IsInt(n int) bool { x := dep.Give(n); _, ok := x.(int); return ok }

func GetP(n int) int {
	x := dep.Give(n)
	if p, ok := x.(dep.P); ok {
		return p.X + int(p.K)
	}
	return -1
}

func IsE(n int) bool { _, ok := dep.Give(n).(error); return ok }

func IsS(n int) bool { _, ok := dep.Give(n).(fmt.Stringer); return ok }

func Same(n int) bool { _, ok := dep2.Mk(n).(dep.P); return ok }

func Must(n int) int { return dep.Give(n).(int) }

func Switch(n int) int {
	switch v := dep.Give(n).(type) {
	case nil:
		return 0
	case dep.Kind:
		return 10 + int(v)
	case dep.P:
		return 20 + v.X
	case int:
		return 40 + v
	}
	return 99
}

// Got gives the any of the other package, also of a type that has no name here.
func Got(n int) any { return dep.Give(n) }

func All(n int) []any { return []any{dep.Give(n), dep2.Mk(n), dep.Kind(n), Kind(n), P{n, 2}} }

func Pass(x any) any { return x }
