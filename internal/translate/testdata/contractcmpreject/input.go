// Package contractcmpreject rejects == and != in contracts when the model
// would compare values instead of Go addresses, errors, or time.Time identity
// (issue #1177).
package contractcmpreject

import "time"

type S struct{ N int }

type WithPtr struct{ P *S }

type WithArrPtr struct{ A [1]*S }

type WithErr struct{ E error }

type WithTime struct{ T time.Time }

//lean:ensures result0 == result1
func NewPtrs() (*S, *S) { return &S{1}, &S{1} }

//lean:ensures p != q
func NeqPtrs(p, q *S) bool { return true }

//lean:requires p == q
func ReqPtrs(p, q *S) bool { return true }

//lean:ensures a == b
func ArrPtrs(a, b [1]*S) bool { return true }

//lean:ensures a == b
func StructPtr(a, b WithPtr) bool { return true }

//lean:ensures a != b
func StructArrPtr(a, b WithArrPtr) bool { return true }

//lean:ensures a == b
func StructErr(a, b WithErr) bool { return true }

//lean:ensures a == b
func ArrErr(a, b [1]error) bool { return true }

//lean:ensures result0 == result1
func Times(a time.Time) (time.Time, time.Time) { return a, a.UTC() }

//lean:ensures a == b
func StructTime(a, b WithTime) bool { return true }

//lean:ensures a != b
func ArrTime(a, b [1]time.Time) bool { return true }

//lean:ensures true
func LoopInv(p, q *S, n int) int {
	//lean:invariant p == q
	//lean:decreases n
	for n > 0 {
		n--
	}
	return n
}
