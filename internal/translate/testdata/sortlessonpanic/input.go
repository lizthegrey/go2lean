package sortlessonpanic

import (
	"sort"
	"time"
)

// Issue #668: a function with //lean:on_panic or a deferred recover can see
// the slice after a panic in a sort, where Go has done a part of the sort, so
// it cannot sort with a less function. A function with //lean:may_panic can,
// if it has neither of the two.

//lean:on_panic len(a) > 1
func OnPanic(a []int) {
	sort.Slice(a, func(i, j int) bool { return 10/(a[i]-a[j]) < 0 })
}

// Both lines: //lean:may_panic does not permit what //lean:on_panic does not.
//
//lean:may_panic
//lean:on_panic len(a) > 1
func Both(a []int) {
	sort.Slice(a, func(i, j int) bool { return 10/(a[i]-a[j]) < 0 })
}

func catch(err *error) {
	if r := recover(); r != nil {
		*err = nil
	}
}

//lean:ensures true
func Recovers(a []int) (err error) {
	defer catch(&err)
	sort.SliceStable(a, func(i, j int) bool { return a[i] < a[j] })
	return nil
}

//lean:may_panic
func RecoversMayPanic(a []int) (err error) {
	defer catch(&err)
	sort.SliceStable(a, func(i, j int) bool { return a[i] < a[j] })
	return nil
}

// Sorts is accepted, and the functions that use it with a recover are not.
//
//lean:may_panic
func Sorts(a []int) {
	sort.Slice(a, func(i, j int) bool { return 10/(a[i]-a[j]) < 0 })
}

func Mid(a []int) { Sorts(a) }

//lean:may_panic
func Chain(a []int) (err error) {
	defer catch(&err)
	Mid(a)
	return nil
}

//lean:on_panic len(a) > 1
func OnPanicChain(a []int) { Mid(a) }

// time.Unix stays an error with //lean:may_panic: its model panics for a large
// sec, and Go returns 1.
//
//lean:may_panic
//lean:ensures sec < 1<<62
func Instant(sec int64) int {
	_ = time.Unix(sec, 0)
	return 1
}

//lean:requires 0 < sec && sec < 1<<40
//lean:ensures true
func instant(sec int64) int64 { return time.Unix(sec, 0).Unix() }

// InstantCall reaches it.
//
//lean:may_panic
//lean:ensures sec < 1<<62
func InstantCall(sec int64) int64 { return instant(sec) }

// A less function that reaches it, also in a sort that is accepted.
//
//lean:may_panic
func InstantLess(a []int64) {
	sort.Slice(a, func(i, j int) bool { return instant(a[i]) < a[j] })
}
