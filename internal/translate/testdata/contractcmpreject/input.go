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

type WithFloat struct{ X float64 }

type G[T any] struct{ V T }

//lean:ensures a == a
func StructFloat(a WithFloat) bool { return true }

//lean:ensures a != b
func ArrFloat(a, b [1]float64) bool { return true }

//lean:ensures a == b
func NestedFloat(a, b [1]WithFloat) bool { return true }

//lean:ensures a == b
func GenericFloat(a, b G[float64]) bool { return true }

//lean:ensures a == b
func Float(a, b float64) bool { return true }

type Shape interface{ Area() int }

type Sq struct{ P *S }

func (Sq) Area() int { return 1 }

type Coded interface {
	error
	Code() int
}

//lean:ensures result0 == result1
func Anys() (any, any) { return Sq{&S{1}}, Sq{&S{1}} }

//lean:ensures result0 != result1
func Shapes() (Shape, Shape) { return Sq{&S{1}}, Sq{&S{1}} }

//lean:ensures a == b
func Codeds(a, b Coded) bool { return true }

//lean:ensures a == b
func ArrAny(a, b [1]any) bool { return true }

//lean:ensures a == b
func StructAny(a, b G[any]) bool { return true }

//lean:ensures a == nil || b == 1
func AnyConst(a, b any) bool { return true }
