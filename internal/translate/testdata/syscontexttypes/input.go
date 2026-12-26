// Package syscontexttypes puts a value of a type of the program in an error or
// a context that is a part of another value. No expression has the type error
// or context.Context, and the package does not import context.
package syscontexttypes

import (
	"time"

	"github.com/kitproj/go2lean/internal/translate/testdata/syscontexttypes/lib"
)

type fieldErr struct{ n int }

func (fieldErr) Error() string { return "" }

type elemErr struct{ n int }

func (elemErr) Error() string { return "" }

type constErr int

func (constErr) Error() string { return "" }

const zero constErr = 0

type fieldCtx int

func (fieldCtx) Deadline() (t time.Time, ok bool) { return }
func (fieldCtx) Done() <-chan struct{}            { return nil }
func (fieldCtx) Err() error                       { return nil }
func (fieldCtx) Value(any) any                    { return nil }

type sliceErr struct{ n int }

func (sliceErr) Error() string { return "" }

type mapErr struct{ n int }

func (mapErr) Error() string { return "" }

type chanErr struct{ n int }

func (chanErr) Error() string { return "" }

type result struct{ err error }

//lean:system
func Field() {
	a := result{fieldErr{1}}
	b := result{fieldErr{2}}
	if a == b {
		panic("the same")
	}
}

//lean:system
func Element() {
	if [1]error{elemErr{1}} == [1]error{} {
		panic("nil")
	}
}

//lean:system
func Const() {
	if [1]error{zero} == [1]error{} {
		panic("nil")
	}
}

//lean:system
func Context() {
	s := lib.S{fieldCtx(0)}
	c := s.Ctx
	if c != nil {
		panic("not nil")
	}
}

//lean:system
func Slice() {
	if len([]error{sliceErr{1}}) != 1 {
		panic("the length")
	}
}

//lean:system
func Map() {
	m := map[int]error{1: mapErr{1}}
	if len(m) != 1 {
		panic("the length")
	}
}

//lean:system
func Channel() {
	ch := make(chan error, 1)
	ch <- chanErr{1}
}
