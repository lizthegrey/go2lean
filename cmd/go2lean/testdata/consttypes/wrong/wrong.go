// Package wrong has the calls of package right, and each contract about them is false in Go (issue
// #1957): it is true if the constants are natural numbers.
package wrong

//lean:ensures c && result == a || !c && result == b
func If[T comparable](c bool, a, b T) T {
	if c {
		return a
	}
	return b
}

//lean:ensures result == a
func Id[T comparable](a T) T { return a }

//lean:ensures result == a
func Fst[T, U comparable](a T, b U) T { return a }

type small int8

//lean:ensures result == false
func Sub(c bool) bool {
	return If(c, 1, 2)-If(c, 3, 4) < 0
}

//lean:ensures result == true
func Mul() bool {
	return Id(int8(100))*Id(int8(2)) > 0
}

//lean:ensures result == false
func Add() bool {
	return Id(uint8(200))+Id(uint8(100)) == 44
}

//lean:ensures result == true
func Shift() bool {
	return Id(uint8(128))<<1 > 0
}

//lean:ensures result == true
func Max() bool {
	return Id(9223372036854775807)+Id(1) > 0
}

//lean:ensures result == true
func Rune() bool {
	return Id('a')-Id('b') == 0
}

//lean:ensures result == false
func MinMax() bool {
	return min(Id(3), 4)-max(Id(5), 1) < 0
}

//lean:ensures result == false
func Nested() bool {
	return Id(Id(3))-Id(Id(5)) < 0
}

//lean:ensures result == false
func Two() bool {
	return Fst(1, true)-Fst(2, false) < 0
}

//lean:ensures result == false
func Named() bool {
	return Id(small(3))-Id(small(5)) < 0
}

//lean:ensures result == false
func Partly() bool {
	return Fst[int](1, true)-Fst[int](2, false) < 0
}

//lean:ensures result == false
func Called() bool {
	return func() int { return 1 }()-func() int { return 2 }() < 0
}

//lean:ensures result == false
func CalledIf(c bool) bool {
	return func() int {
		if c {
			return 1
		}
		return 2
	}()-func() int { return 3 }() < 0
}

//lean:ensures result == false
func CalledSmall() bool {
	return func() uint8 { return 200 }()+func() uint8 { return 100 }() == 44
}
