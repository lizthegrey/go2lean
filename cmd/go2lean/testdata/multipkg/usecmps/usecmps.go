// Package usecmps has functions of another package of the program as values.
package usecmps

import cc "example.com/multipkg/cmps"

//lean:ensures result == 7
func Zero() int {
	f := cc.Seven
	return f()
}

type Box struct {
	Less func(a, b int) bool
	N    int
}

//lean:ensures result.N == n
func Field(n int) Box { return Box{Less: cc.Less, N: n} }

//lean:ensures true
func Ret() func(a, b int) bool { return cc.Less }

//lean:ensures true
func Multi() func(int) (int, bool) { return (cc.Two) }

//lean:ensures true
func NoResult() func(int) { return cc.Nothing }

//lean:ensures result == (f != nil)
func isSet(f func(int, int) bool) bool { return f != nil }

//lean:ensures result
func Arg() bool { return isSet(cc.Less) }

//lean:ensures true
func Elem() []func(int, int) bool { return []func(int, int) bool{cc.Less} }

//lean:ensures result == (a < b)
func Call(a, b int) bool {
	var f func(int, int) bool = cc.Less
	return f(a, b)
}
