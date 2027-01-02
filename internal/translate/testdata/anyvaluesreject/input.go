// Package anyvaluesreject writes the memory of a slice that an any has.
package anyvaluesreject

import (
	"slices"
	"sort"
	"time"
)

type L struct{ A any }

// A write through the slice is seen in the any.
//
//lean:ensures result == 1
func Write(n int) int {
	s := []int{1}
	var x any = s
	s[0] = 2
	return x.([]int)[0]
}

//lean:ensures result == 1
func WriteBack(n int) int {
	s := []int{1}
	var x any = s
	x.([]int)[0] = 2
	return s[0]
}

//lean:ensures result == 1
func WriteOut(n int) int {
	s := []int{1}
	var x any = s
	t := x.([]int)
	t[0] = 2
	return s[0]
}

//lean:ensures true
func Param(s []int) any { return s }

//lean:ensures true
func Field(s []int) L { return L{s} }

func put(x any) { x.([]int)[0] = 9 }

//lean:ensures result == 1
func Call() int {
	s := []int{1}
	put(s)
	return s[0]
}

//lean:ensures result == 1
func CallSwitch() int {
	s := []int{1}
	var x any = s
	switch v := x.(type) {
	case []int:
		v[0] = 5
	}
	return s[0]
}

//lean:ensures result == 1
func Map() int {
	s := []int{1}
	m := map[string]any{"a": s}
	s[0] = 4
	return m["a"].([]int)[0]
}

//lean:ensures result == 1
func Elem() int {
	s := []int{1}
	m := []any{s}
	s[0] = 4
	return m[0].([]int)[0]
}

func id(x any) any { return x }

//lean:ensures result == 1
func Through() int {
	s := []int{1}
	x := id(s)
	s[0] = 4
	return x.([]int)[0]
}

//lean:ensures true
func Get(x any) []int { return x.([]int) }

func mut(x any) {
	s, ok := x.([]int)
	if ok && len(s) > 0 {
		s[0] = 9
	}
}

//lean:ensures result == 1
func CallMut() int {
	s := []int{1}
	mut(s)
	return s[0]
}

func srt(x any) {
	s, _ := x.([]int)
	sort.Ints(s)
}

func app(x any) []int {
	s, _ := x.([]int)
	return append(s[:0], 8)
}

func sw(x any) {
	switch s := x.(type) {
	case []int:
		s[0] = 3
	}
}

func first(xs ...any) []int { s, _ := xs[0].([]int); return s }

//lean:ensures result == 1
func Variadic() int {
	s := []int{1}
	t := first(s)
	t[0] = 2
	return s[0]
}

//lean:ensures true
func ParamWrite(x any) {
	s, ok := x.([]int)
	if ok && len(s) > 0 {
		s[0] = 1
	}
}

//lean:ensures result == 2
func CallSort() int {
	s := []int{2, 1}
	srt(s)
	return s[0]
}

//lean:ensures result == 1
func CallApp() int {
	s := []int{1}
	app(s)
	return s[0]
}

//lean:ensures result == 1
func CallSw() int {
	s := []int{1}
	sw(s)
	return s[0]
}

func lit(x any) {
	f := func() {
		s, _ := x.([]int)
		slices.Reverse(s)
	}
	f()
}

//lean:ensures result == 1
func CallLit() int {
	s := []int{1, 2}
	lit(s)
	return s[0]
}

// Other types of package time have no form.
//
//lean:ensures true
func Month(m time.Month) any { return m }

//lean:ensures true
func Time(t time.Time) any { return t }

//lean:ensures true
func Months(m []time.Month) bool {
	var x any = append([]time.Month(nil), m...)
	return x != nil
}

// A NaN is not equal to itself.
//
//lean:ensures result
func equalFloats(a, b float64) bool {
	var x, y any = a, b
	return x == y
}

// Go panics: a slice has no ==.
//
//lean:ensures result
func equalSlices(a, b []int) bool {
	var x any = append([]int(nil), a...)
	var y any = append([]int(nil), b...)
	return x == y
}
