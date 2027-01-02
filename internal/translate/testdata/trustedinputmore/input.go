// Package trustedinputmore has //lean:trusted functions that read an input in a less usual form
// (issue #897): the order of a map, or an address. They are in GoIO. The
// functions with a name that starts with ok read none.
package trustedinputmore

import (
	"fmt"
	"maps"
	"reflect"
	"strings"
)

func drop(k string, v int) bool { return v == 0 }

//lean:trusted
func maprange2(m map[string]int) (x int) {
	for _, x = range m {
	}
	return x
}

//lean:trusted
func maprangek(m map[string]int) (k string) {
	for k = range m {
	}
	return k
}

//lean:trusted
func delfunc(m map[string]int) (s string) {
	c := maps.Clone(m)
	maps.DeleteFunc(c, func(k string, v int) bool { s += k; return false })
	return s
}

//lean:trusted
func eqfunc(m map[string]int) (s string) {
	maps.EqualFunc(m, m, func(v, w int) bool { s += string(rune(v)); return true })
	return s
}

//lean:trusted
func delcall(m map[string]int) int { c := maps.Clone(m); maps.DeleteFunc(c, drop); return len(c) }

//lean:trusted
func sprintval(p *int) string { f := fmt.Sprint; return f(p) }

//lean:trusted
func denan(p, q *float64) bool { return reflect.DeepEqual(p, q) }

//lean:trusted
func denans(p, q map[string]float64) bool { return reflect.DeepEqual(p, q) }

//lean:trusted
func dellen(m map[int]int) int {
	n := maps.Clone(m)
	maps.DeleteFunc(n, func(k, v int) bool { return len(n) > 1 })
	return len(n)
}

//lean:trusted
func delother(m map[int]int) int {
	n := maps.Clone(m)
	maps.DeleteFunc(n, func(k, v int) bool { _, ok := n[k^1]; return ok })
	return len(n)
}

//lean:trusted
func delcount(m map[int]int) int {
	n, c := maps.Clone(m), 0
	maps.DeleteFunc(n, func(k, v int) bool { c++; return false })
	return n[1] + c
}

//lean:trusted
func delfirst(m map[int]int) int {
	n, c := maps.Clone(m), 0
	maps.DeleteFunc(n, func(k, v int) bool { c++; return c == 1 })
	return n[1]
}

type holder struct{ m map[int]int }

//lean:trusted
func delfield(p *holder) {
	maps.DeleteFunc(p.m, func(k, v int) bool { return len(p.m) > 1 })
}

//lean:trusted
func deldiv(m map[int]int) int {
	n := maps.Clone(m)
	maps.DeleteFunc(n, func(k, v int) bool { return 10/v > 0 })
	return len(n)
}

//lean:trusted
func delrem(m map[int]int) int {
	n := maps.Clone(m)
	maps.DeleteFunc(n, func(k, v int) bool { return 10%v == 0 })
	return len(n)
}

//lean:trusted
func delshift(m map[int]int) int {
	n := maps.Clone(m)
	maps.DeleteFunc(n, func(k, v int) bool { return 1<<v > 4 })
	return len(n)
}

//lean:trusted
func delindex(m map[int]int, xs [4]int) int {
	n := maps.Clone(m)
	maps.DeleteFunc(n, func(k, v int) bool { return xs[v] == 0 })
	return len(n)
}

//lean:trusted
func delfor(m map[int]int) int {
	n := maps.Clone(m)
	maps.DeleteFunc(n, func(k, v int) bool {
		for i := 0; i < 2; i++ {
			v++
		}
		return v == 0
	})
	return len(n)
}

//lean:trusted
func delrepeat(m map[int]int) int {
	n := maps.Clone(m)
	maps.DeleteFunc(n, func(k, v int) bool { return strings.Repeat("a", v) == "a" })
	return len(n)
}

//lean:trusted
func eqdiv(m, n map[int]int) bool {
	return maps.EqualFunc(m, n, func(a, b int) bool { return 10/a == 10/b })
}

type failure struct{ n int }

func (failure) Error() string { return "" }

//lean:trusted
func delassert(m map[string]error) int {
	n := maps.Clone(m)
	maps.DeleteFunc(n, func(k string, v error) bool { return v.(failure).n == 0 })
	return len(n)
}

//lean:trusted
func deliface(m map[string]error) int {
	n := maps.Clone(m)
	maps.DeleteFunc(n, func(k string, v error) bool { return v == v })
	return len(n)
}

//lean:trusted
func okswitch(m map[int]int, lim int) int {
	n := maps.Clone(m)
	maps.DeleteFunc(n, func(k, v int) bool {
		switch v {
		case 1, 2:
			return true
		}
		return v%3 == 0 && k < lim
	})
	return len(n)
}

//lean:trusted
func okblank(m map[string]int) (n int) {
	for _, _ = range m {
		n++
	}
	return n
}

//lean:trusted
func okdel(m map[string]int) int {
	c := maps.Clone(m)
	maps.DeleteFunc(c, func(k string, v int) bool { w := v; w++; return w == 0 || strings.HasPrefix(k, "a") })
	return len(c)
}

//lean:trusted
func okeq(m, n map[string]int) bool {
	return maps.EqualFunc(m, n, func(v, w int) bool { return -v == -w })
}

//lean:trusted
func okde(p, q *int) bool { return reflect.DeepEqual(p, q) }

//lean:trusted
func okdef(p, q float64) bool { return reflect.DeepEqual(p, q) }
