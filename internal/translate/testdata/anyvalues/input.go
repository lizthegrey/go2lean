// Package anyvalues has a float, a time.Duration and slices of basic types in an any (issue #135).
package anyvalues

import "time"

//lean:ensures ok && result == d
func DurRound(d time.Duration) (result time.Duration, ok bool) {
	var x any = d
	result, ok = x.(time.Duration)
	return
}

//lean:ensures !result
func DurNotInt(d time.Duration) bool {
	var x any = d
	_, ok := x.(int64)
	return ok
}

//lean:ensures !result
func IntNotDur(d int64) bool {
	var x any = d
	_, ok := x.(time.Duration)
	return ok
}

//lean:ensures ok && len(r) == len(s)
func Slice(s []int) (r []int, ok bool) {
	var x any = append([]int(nil), s...)
	r, ok = x.([]int)
	return
}

//lean:ensures !result
func EmptyOther() bool {
	var x any = []int{}
	_, ok := x.([]string)
	return ok
}

//lean:ensures !result
func DurSlice() bool {
	var x any = []time.Duration{}
	_, ok := x.([]int64)
	return ok
}

//lean:ensures !result
func FloatOther(f float64) bool {
	var x any = f
	_, ok := x.(float32)
	return ok
}

//lean:ensures result == 2
func Switch(f float32) int {
	var x any = f
	switch x.(type) {
	case float64:
		return 1
	case float32:
		return 2
	case []float32:
		return 3
	}
	return 4
}

//lean:ensures result
func NilSliceNotNil() bool {
	var x any = []int(nil)
	return x != nil
}

// Byte and uint8 are one type.
//
//lean:ensures result
func Bytes() bool {
	var x any = []byte{1}
	_, ok := x.([]uint8)
	return ok
}

// A nil slice in an any is a nil slice when it comes out.
//
//lean:ensures n == 0 && ok
func NilSlice() (n int, ok bool) {
	var x any = []string(nil)
	s, ok := x.([]string)
	return len(s), ok
}

type Conf struct {
	Name string
	Val  any
}

//lean:ensures result == d
func InField(d time.Duration) time.Duration {
	c := Conf{"d", d}
	v, ok := c.Val.(time.Duration)
	if !ok {
		return 0
	}
	return v
}

//lean:ensures result != nil
func Conv(s []string) any {
	out := make([]bool, len(s))
	return out
}

//lean:ensures result != nil
func Give(d time.Duration, f float64, k int) any {
	switch k {
	case 0:
		return d
	case 1:
		return f
	case 2:
		return []time.Duration{d}
	case 3:
		return float32(f)
	}
	return []float64{f, f}
}

// Take gets each value that an any can have.
//
//lean:ensures 0 <= result && result <= 3
func Take(x any) int {
	switch v := x.(type) {
	case float64, float32:
		return 1
	case []string:
		if len(v) == 0 {
			return 2
		}
	case time.Duration:
		return 3
	}
	return 0
}
