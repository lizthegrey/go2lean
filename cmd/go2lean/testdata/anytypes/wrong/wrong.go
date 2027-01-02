// Package wrong has contracts that are false in Go: a time.Duration has a String method, and the
// type of an any is the whole type.
package wrong

import (
	"fmt"
	"time"
)

type Str interface{ String() string }

// A time.Duration has a String method: Go gives true.
//
//lean:ensures !result
func DurStr(d time.Duration) bool {
	var x any = d
	_, ok := x.(Str)
	return ok
}

//lean:ensures !result
func DurStringer(d time.Duration) bool {
	var x any = d
	_, ok := x.(fmt.Stringer)
	return ok
}

//lean:ensures !result
func DurParam(x any) bool {
	_, ok := x.(Str)
	return ok
}

//lean:ensures !result
func DurSwitch(d time.Duration) bool {
	var x any = d
	switch x.(type) {
	case Str:
		return true
	}
	return false
}

//lean:ensures !result
func SameSlice() bool {
	var x any = []byte{}
	_, ok := x.([]uint8)
	return ok
}

//lean:ensures ok
func OtherSlice() (ok bool) {
	var x any = []int{}
	_, ok = x.([]string)
	return
}

//lean:ensures ok
func DurationIsInt(d time.Duration) (ok bool) {
	var x any = d
	_, ok = x.(int64)
	return
}

//lean:ensures ok
func OtherFloat(f float32) (ok bool) {
	var x any = f
	_, ok = x.(float64)
	return
}

//lean:ensures result
func NilSliceIsNil() bool {
	var x any = []int(nil)
	return x == nil
}
