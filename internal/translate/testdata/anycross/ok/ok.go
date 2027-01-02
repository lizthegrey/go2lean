// Package ok uses an any of package dep in a type argument, and drops one.
package ok

import "example.com/anycross/dep"

//lean:ensures true
func Generic(n int, p dep.Pair[string, any]) (bool, string) {
	var x any = n
	y := dep.Id(x)
	return y == nil, dep.First(p)
}

// A method of a generic type has the any of its type argument too.
//
//lean:ensures true
func Method(p dep.Pair[string, any], n int) (bool, bool) {
	return p.Value() == nil, p.With(n).Value() == nil
}

// Nothing uses the any that these give.
//
//lean:ensures true
func Dropped(n int) int {
	dep.Give(n)
	_ = dep.Give(n)
	_, m := dep.Two(n)
	defer dep.Give(n)
	return n + m
}

//lean:trusted
//lean:ensures true
func Trusted(n int) bool { return dep.Is(n) }
