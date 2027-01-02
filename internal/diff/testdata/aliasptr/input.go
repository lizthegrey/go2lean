// Package aliasptr uses an alias of a pointer to a struct in concurrent
// programs: it is the pointer type (#1552).
package aliasptr

import (
	"sync/atomic"

	"github.com/kitproj/go2lean/internal/diff/testdata/aliasptr/dep"
)

func want(ok bool) {
	if !ok {
		panic("want")
	}
}

func add(p dep.P, n int) { p.X += n }

func write(i dep.I) { *i = 7 }

//lean:system
func SharedOK() {
	c := &dep.T{X: 1, Y: 2}
	var p dep.P = c
	p.X++
	add(p, 3)
	add(c, 4)
	want(c.X == 9 && p.X == 9 && p.Y == 2)
	n := 0
	write(&n)
	want(n == 7)
}

//lean:system
func AliasRace() {
	c := &dep.T{}
	var p dep.P = c
	done := make(chan int)
	go func() {
		c.X = 1
		done <- 1
	}()
	p.X = 2
	<-done
}

//lean:system
func NilIntPanic() {
	var i dep.I
	write(i)
}

func count(n dep.Counter) {
	if n.Add(1) < 0 {
		panic("negative")
	}
}

// The counter has 32 bits: it wraps.
//
//lean:system
func CounterPanic() {
	var n atomic.Int32
	n.Store(2147483647)
	count(&n)
}

func raise(f dep.Flag) bool { return f.Swap(true) }

func isNil(i dep.I) bool { return i == nil }

//lean:system
func FlagOK() {
	var f atomic.Bool
	was := raise(&f)
	want(!was && f.Load())
	n := 0
	want(isNil(nil) && !isNil(&n))
}

//lean:system
func MapPanic() {
	c := &dep.T{X: 1}
	m := map[string]dep.P{"a": c, "none": nil}
	m["a"].X++
	add(m["a"], 2)
	p, ok := m["a"]
	want(ok && p == c && c.X == 4 && isNilT(m["none"]))
	m["b"].X = 1
}

func isNilT(p dep.P) bool { return p == nil }
