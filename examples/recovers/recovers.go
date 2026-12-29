// Package recovers has functions that recover from a panic with a deferred
// call, and a condition on a panic (//lean:on_panic).
package recovers

import "errors"

// ErrShort is the error of a buffer that is too short.
var ErrShort = errors.New("the buffer is too short")

// recoverBlock gives its caller an error after a panic, and keeps the error
// that the caller returns.
//
//lean:requires e != nil
//lean:ensures e != nil
//lean:ensures (*e == nil) == (old(*e) == nil && !panicking())
//lean:ensures old(*e) == nil && panicking() ==> errors.Is(*e, ErrShort)
func recoverBlock(e *error) {
	if r := recover(); r != nil && *e == nil {
		*e = ErrShort
	}
}

// put writes v at dst[di]. It does not check di: Go panics.
//
//lean:requires 0 <= di
//lean:on_panic len(dst) <= di
//lean:ensures result == di+1 && di < len(dst) && dst[di] == v
//lean:ensures len(dst) == len(old(dst))
//lean:ensures forall k int :: 0 <= k && k < len(dst) && k != di ==> dst[k] == old(dst)[k]
func put(dst []byte, di int, v byte) int {
	dst[di] = v
	return di + 1
}

// Copy copies src to dst. After an error the bytes of dst are unknown.
//
//lean:ensures len(dst) == len(old(dst))
//lean:ensures len(src) <= len(dst) ==> err == nil && n == len(src)
//lean:ensures len(src) > len(dst) ==> errors.Is(err, ErrShort) && n == 0
//lean:ensures err == nil ==> forall k int :: 0 <= k && k < len(src) ==> dst[k] == src[k]
func Copy(dst, src []byte) (n int, err error) {
	defer recoverBlock(&err)
	di := 0
	//lean:invariant 0 <= di && di <= len(src) && di <= len(dst) && len(dst) == len(old(dst))
	//lean:invariant forall k int :: 0 <= k && k < di ==> dst[k] == src[k]
	//lean:decreases len(src) - di
	for di < len(src) {
		di = put(dst, di, src[di])
	}
	return di, nil
}

// Write copies src into dst at i, or gives an error if dst is too short. With its
// first statement after the defer, dst has no room past its length, so that Go panics.
//
//lean:requires 0 <= i && i <= 1000 && len(src) <= 1000
//lean:ensures len(dst) == len(old(dst))
//lean:ensures (err != nil) == (i+len(src) > len(dst))
func Write(dst []byte, i int, src []byte) (err error) {
	defer recoverBlock(&err)
	dst = dst[:len(dst):len(dst)]
	fill(dst, i, src)
	return nil
}

// fill gets only slices with no room past their length.
//
//lean:requires 0 <= i && i <= 1000 && len(src) <= 1000
//lean:on_panic i+len(src) > len(dst)
//lean:ensures len(dst) == len(old(dst)) && i+len(src) <= len(dst)
func fill(dst []byte, i int, src []byte) { copy(dst[i:i+len(src)], src) }

// Index gives s[i], or an error if there is none.
//
//lean:ensures (err == nil) == (0 <= i && i < len(s))
//lean:ensures err == nil ==> v == s[i]
//lean:ensures err != nil ==> v == 0
func Index(s []int, i int) (v int, err error) {
	defer recoverBlock(&err)
	return s[i], nil
}

// Div divides, and gives an error for a division by zero.
//
//lean:ensures (err != nil) == (b == 0)
func Div(a, b int) (_ int, err error) {
	defer recoverBlock(&err)
	return a / b, nil
}

// quiet drops a panic.
func quiet() { recover() }

// First gives the first element, or 0 if there is none.
//
//lean:ensures len(s) > 0 ==> result == s[0]
//lean:ensures len(s) == 0 ==> result == 0
func First(s []int) int {
	defer quiet()
	return s[0]
}

// Plain calls recoverBlock with no defer: recover gives nil.
//
//lean:ensures result == nil
func Plain() error {
	var err error
	recoverBlock(&err)
	return err
}
