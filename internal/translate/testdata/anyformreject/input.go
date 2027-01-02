// Package anyformreject has the types with no form in an any.
package anyformreject

type WithFunc struct{ F func(int) int }

type WithMap struct{ M map[string]int }

type Kids struct{ Next *Kids }

type MyErr struct{ N int }

func (e MyErr) Error() string { return "my" }

type PtrErr struct{ N int }

func (e *PtrErr) Error() string { return "ptr" }

// *PtrErr is an error type, and PtrErr is not.
type WithPtrErr struct{ E *PtrErr }

type WithErrType struct{ E MyErr }

type Deep struct{ W []WithMap }

// Plain is an error with no struct: x.(error) finds it in Go, and it has no form of an
// error in the model.
type Plain int

func (p Plain) Error() string { return "plain" }

type Gen[T any] struct{ V T }

func Func() any { return WithFunc{} }

func Map() any { return WithMap{} }

func Self() any { return Kids{} }

func ErrType() any { return WithErrType{} }

func PtrErrType() any { return WithPtrErr{} }

func Nested() any { return Deep{} }

func PlainErr() any { return Plain(1) }

func Generic() any { return Gen[int]{1} }

func Assert(x any) bool { _, ok := x.(WithMap); return ok }

func Pointer() any { return &WithMap{} }

func Slice() any { return []error{nil} }

func Array() any { return [1]int{1} }

// An error type is an error in an any, and never a struct: this is accepted.
func Ok() any { return MyErr{1} }
