package lib

import (
	"sort"
	"time"
)

// Take is fine without //lean:may_panic, but a //lean:may_panic function of
// another package that calls it can prove a false postcondition (issue #407).
//
//lean:requires 0 <= n && n <= len(s)
//lean:ensures result == n
func Take(s []int, n int) int {
	t := s[:n]
	return len(t)
}

// Wrap reaches Take.
func Wrap(s []int, n int) int { return Take(s, n) }

// Whole slices up to len(s) only.
func Whole(s []int) int { return len(s[:len(s)]) }

// SortBy sorts with a less function: a //lean:on_panic function of another
// package that calls it is rejected, and a //lean:may_panic one is not (issue #668).
func SortBy(a []int) {
	sort.Slice(a, func(i, j int) bool { return a[i] < a[j] })
}

func unlock() {}

// Deferred has a deferred call: a function of another package with
// //lean:on_panic that calls it is rejected.
func Deferred(a []int) {
	defer unlock()
	a[0] = 1
}

// Cutter is an interface whose method reaches a slice expression, also for a
// function of another package that calls it.
type Cutter interface{ Cut(s []int, n int) int }

type cutter struct{ k int }

//lean:requires 0 <= n && n <= len(s)
func (c cutter) Cut(s []int, n int) int { return len(s[:n]) }

func NewCutter() Cutter { return cutter{1} }

//lean:requires c != nil && 0 <= n && n <= len(s)
func UseCutter(c Cutter, s []int, n int) int { return c.Cut(s, n) }

// Holder has a method Get with other parameters than the one of an interface of
// package app.
type Holder struct{ K int }

//lean:requires 0 <= n && n <= len(s)
func (h Holder) Get(s []int, n int) int { return len(s[:n]) }

// Read makes Holder an io.Reader.
//
//lean:requires len(b) >= 3
func (h Holder) Read(b []byte) (int, error) { return len(b[:3]), nil }

// Peeker has a method with a name that no method of package app has.
type Peeker interface{ Peek(s []int, n int) int }

type peeker struct{ k int }

//lean:requires 0 <= n && n <= len(s)
func (p peeker) Peek(s []int, n int) int { return len(s[:n]) }

func NewPeeker() Peeker { return peeker{1} }

// Instant calls time.Unix: a //lean:may_panic function of another package that
// calls it is rejected.
//
//lean:requires 0 < sec && sec < 1<<40
func Instant(sec int64) int64 { return time.Unix(sec, 0).Unix() }
