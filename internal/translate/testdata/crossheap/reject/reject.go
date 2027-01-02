// Package reject calls functions of another package that use its state, where the model would
// miss a write or has no state (issue #1566).
package reject

import "example.com/crossheap/lib"

var mine int

//lean:may_panic
func Param(l *lib.List, xs []int) int { l.SetBuf(xs); xs[0] = 5; return l.Buf()[0] }

//lean:may_panic
func Result(l *lib.List) int { b := l.Buf(); b[0] = 5; return l.Buf()[0] }

//lean:may_panic
func Later(l *lib.List) int { b := l.Buf(); l.WriteBuf(9); return b[0] }

//lean:may_panic
func Id(xs []int) int { ys := lib.Id(xs); xs[0] = 4; return ys[0] }

type mem struct{ xs []int }

//lean:may_panic
func Any(l *lib.List, m mem) { l.AddAny(m); m.xs[0] = 5 }

//lean:may_panic
func Literal(l *lib.List) int { l.Each(func(x int) { mine = x }); return mine }

//lean:may_panic
func Unseen(l *lib.List, f func(int)) int { mine = 1; l.Each(f); return mine }

//lean:may_panic
func Defer(l *lib.List) int { defer l.SetFirst(3); return l.First() }

//lean:may_panic
func Value(l *lib.List) int { f := l.First; l.SetFirst(4); return f() }

//lean:ensures true
func Generic() int { return lib.First(3) }

//lean:may_panic
func Order(l *lib.List) int { return mine + bump(l) }

//lean:may_panic
func bump(l *lib.List) int { mine++; l.SetFirst(1); return l.First() }
