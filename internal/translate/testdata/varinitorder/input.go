package main

var derived = base + 1
var base = 10
var initFlag int

func init() {
	initFlag = 100
}

func packageInitOrder() int {
	return derived + initFlag
}

var (
	third  = second * 2
	second = first + 1
	first  = 5
	table  = [3]int{third, second, first}
)

func useTable() int {
	return table[0]
}

// Two variables of one declaration, with another one between them: Go initialises one, mid and
// then two (issue #1780).
var one, two = 1, mid * 10

var mid = one + 1

// swapA needs swapB, which is after it in the same declaration.
var swapA, swapB = swapB + "a", "b"

func Between() int { return two }

func Swap() string { return swapA }
