// Package recovered has functions that recover from a panic, and conditions on a
// panic (//lean:on_panic).
package recovered

import (
	"errors"
	"sync"
)

var ErrShort = errors.New("short")

// recoverBlock sets the error of its caller after a panic.
//
//lean:requires e != nil
//lean:ensures e != nil
//lean:ensures old(*e) == nil && panicking() ==> errors.Is(*e, ErrShort)
//lean:ensures (*e == nil) == (old(*e) == nil && !panicking())
func recoverBlock(e *error) {
	if r := recover(); r != nil && *e == nil {
		*e = ErrShort
	}
}

// Put writes v at dst[di], and panics if dst is too short.
//
//lean:requires 0 <= di
//lean:on_panic len(dst) <= di
//lean:ensures len(dst) == len(old(dst)) && di < len(dst) && dst[di] == v
//lean:ensures result == di+1
//lean:ensures forall k int :: 0 <= k && k < len(dst) && k != di ==> dst[k] == old(dst)[k]
func Put(dst []byte, di int, v byte) int {
	dst[di] = v
	return di + 1
}

// Copy copies src to dst.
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
		di = Put(dst, di, src[di])
	}
	return di, nil
}

// Direct has no contract for what it calls: it panics itself. It has a return in a loop,
// and Go gives 0 for the first result after a panic.
//
//lean:ensures (i < 0 || i >= len(s)) ==> errors.Is(result1, ErrShort) && result0 == 0
//lean:ensures 0 <= i && i < len(s) ==> result1 == nil && result0 == s[i]
func Direct(s []int, i int) (int, error) {
	return direct(s, i)
}

//lean:ensures (i < 0 || i >= len(s)) ==> errors.Is(err, ErrShort) && res == 0
//lean:ensures 0 <= i && i < len(s) ==> err == nil && res == s[i]
func direct(s []int, i int) (res int, err error) {
	defer recoverBlock(&err)
	return s[i], nil
}

// Written writes its named results before it panics: go2lean knows nothing
// about them then, apart from what the deferred call does.
//
//lean:ensures err == nil ==> n == 9
//lean:ensures len(s) == 0 ==> err != nil
func Written(s []int) (n int, err error) {
	defer recoverBlock(&err)
	n = 7
	n += s[0] - s[0]
	n = 9
	return
}

// Div recovers from a division by zero.
//
//lean:ensures (err != nil) == (b == 0)
func Div(a, b int) (_ int, err error) {
	defer recoverBlock(&err)
	return a / b, nil
}

// Explicit panics itself.
//
//lean:ensures (err != nil) == (a < 0)
func Explicit(a int) (_ int, err error) {
	defer recoverBlock(&err)
	if a < 0 {
		panic("negative")
	}
	return a, nil
}

// Own gives an error itself, which the deferred call keeps.
//
//lean:ensures (err == nil) == (a >= 0)
func Own(a int) (_ int, err error) {
	defer recoverBlock(&err)
	if a < 0 {
		return 1, ErrShort
	}
	return a, nil
}

// Plain calls recoverBlock itself: recover gives nil.
//
//lean:ensures result == nil
func Plain() error {
	var err error
	recoverBlock(&err)
	return err
}

// quiet recovers and does nothing.
func quiet() { recover() }

// Quiet returns 0 after a panic, as its result has no name.
//
//lean:ensures len(s) > 0 ==> result == s[0]
//lean:ensures len(s) == 0 ==> result == 0
func Quiet(s []int) int {
	defer quiet()
	return s[0]
}

// Find has a return in a loop.
//
//lean:ensures err == nil ==> 0 <= at && at < len(s) && s[at] == x
func Find(s []int, x int) (at int, err error) {
	defer recoverBlock(&err)
	i := 0
	//lean:invariant 0 <= i && i <= len(s)
	//lean:decreases len(s) - i
	for {
		if s[i] == x {
			return i, nil
		}
		i++
	}
}

// Labels has a goto after the defer.
//
//lean:ensures err == nil ==> 0 <= at && at < len(s) && s[at] == x
func Labels(s []int, x int) (at int, err error) {
	defer recoverBlock(&err)
	i := 0
	//lean:invariant 0 <= i && i <= len(s)
	//lean:decreases len(s) - i
again:
	if s[i] != x {
		i++
		goto again
	}
	return i, nil
}

type tables struct {
	hash  [4]uint16
	n     int
	extra []int
}

// Struct writes a struct: after a panic its arrays have their length.
//
//lean:requires t != nil && len(t.hash) == 4
//lean:ensures t != nil && len(t.hash) == 4
func Struct(t *tables, i int) (err error) {
	defer recoverBlock(&err)
	t.n = 1
	t.hash[i&3] = 1
	t.hash[i] = 2
	return nil
}

// Outer uses Struct after a panic.
//
//lean:ensures true
func Outer(i int) int {
	var t tables
	if err := Struct(&t, i); err != nil {
		return int(t.hash[3])
	}
	return t.n
}

// Until copies to the first zero, and returns in the loop.
//
//lean:ensures len(dst) == len(old(dst))
//lean:ensures err == nil ==> 0 <= n && n <= len(src) && n <= len(dst)
//lean:ensures err == nil ==> forall k int :: 0 <= k && k < n ==> dst[k] == src[k] && src[k] != 0
//lean:ensures err != nil ==> n == 0 && len(src) > len(dst)
func Until(dst, src []byte) (n int, err error) {
	defer recoverBlock(&err)
	//lean:invariant 0 <= i && i <= len(src) && i <= len(dst) && len(dst) == len(old(dst))
	//lean:invariant forall k int :: 0 <= k && k < i ==> dst[k] == src[k] && src[k] != 0
	//lean:decreases len(src) - i
	for i := 0; i < len(src); i++ {
		if src[i] == 0 {
			return i, nil
		}
		dst[i] = src[i]
	}
	return len(src), nil
}

// Grid jumps out of an outer loop.
//
//lean:ensures err == nil ==> n >= 0
func Grid(a, b []int) (n int, err error) {
	defer recoverBlock(&err)
	c := 0
	//lean:invariant 0 <= c && c <= i && 0 <= i && i <= len(a)
	//lean:decreases len(a) - i
outer:
	for i := 0; i < len(a); i++ {
		//lean:invariant 0 <= c && c <= i && 0 <= i && i < len(a) && 0 <= j
		//lean:decreases 10 - j
		for j := 0; j < 10; j++ {
			if a[i] == b[j] {
				c++
				continue outer
			}
			if b[j] == 7 {
				break outer
			}
		}
	}
	return c, nil
}

// hashes is a generic struct: a panic keeps the length of slots, and the
// fields that nothing in the call writes: start, but not used, base or limit.
type hashes[T any] struct {
	slots [4]T
	start int
	used  int
	base  int
	limit int
}

// first reads a field, and sets a slot.
func (h *hashes[T]) first(i int) int {
	h.slots[i&3] = h.slots[0]
	h.used++
	return h.start
}

func setBase[T any](h *hashes[T]) { h.base = 7 }

func set(p *int) { *p = 1 }

// Hash writes fields itself, in a method and in a function.
//
//lean:requires h != nil
//lean:ensures len(h.slots) == len(old(h.slots)) && h.start == old(h.start)
func Hash[T any](h *hashes[T], i int) (n int, err error) {
	defer recoverBlock(&err)
	n = h.first(i)
	setBase(h)
	set(&h.limit)
	h.slots[i] = h.slots[0]
	return n, nil
}

// All gives its pointer to an assignment, so it can write each field.
func All(t *tables, i int) (err error) {
	defer recoverBlock(&err)
	*t = tables{n: 1}
	t.hash[i] = 2
	return nil
}

// put sets *e after a panic.
//
//lean:requires e != nil
//lean:ensures e != nil
//lean:ensures panicking() ==> *e == a
//lean:ensures !panicking() ==> *e == old(*e)
func put(e *int, a int) {
	if recover() != nil {
		*e = a
	}
}

var i_1 = 100 // a name that the model could give the parameter i of First

// First changes its parameter after the defer, which has the first value.
//
//lean:ensures n == old(i)
func First(i int) (n int) {
	defer put(&n, i)
	i = 5
	var z []int
	return z[i]
}

// Hundred reads the variable.
func Hundred() int { return i_1 }

type cell struct {
	at [2]int
	n  int
}

type row struct {
	c cell
	k [3]uint8
}

// Results writes an array and a struct with arrays: after a panic they have
// their lengths.
//
//lean:ensures len(a) == 2 && len(r.c.at) == 2 && len(r.k) == 3
func Results(xs []int, i int) (a [2]int, r row, err error) {
	defer recoverBlock(&err)
	a[0] = 1
	r.c.n = 2
	r.k[1] = uint8(xs[i])
	return
}

// Last reads the results of Results, which can not panic.
//
//lean:ensures true
func Last(xs []int, i int) int {
	a, r, _ := Results(xs, i)
	return a[1] + r.c.at[1] + int(r.k[2])
}

// Unlocks has a deferred Unlock, which cannot end the program.
//
//lean:on_panic i < 0
//lean:ensures result == i
func Unlocks(i int) int {
	var m sync.Mutex
	m.Lock()
	defer m.Unlock()
	if i < 0 {
		panic("negative")
	}
	return i
}

type noter interface{ note() }

type loud struct{}

func (loud) note() {}

type hidden struct{}

//lean:trusted
func (hidden) note() { recover() }

// Notes calls a method that can be one that recovers: a plain call.
func Notes(n noter) { n.note() }

type dict struct {
	at [4]uint16
	n  int
}

type coder struct {
	out  [4]byte
	text []byte //lean:reads
	dict *dict
	next *dict
}

// find reads numbers behind a pointer field, and elements of a //lean:reads field.
//
//lean:requires c != nil && c.dict != nil && 0 <= i && i < len(c.text)
//lean:ensures true
func (c *coder) find(i int) int { return int(c.dict.at[i&3]) + int(c.text[i]) + (*c.dict).n }

// Code keeps text and dict after a panic, and not next.
//
//lean:requires c != nil && c.dict != nil && c.next != nil && 0 <= i && i < len(c.text)
//lean:ensures c != nil && c.dict != nil && c.dict.n == old(c.dict.n)
//lean:ensures len(c.text) == len(old(c.text)) && c.text[i] == old(c.text[i])
//lean:ensures (err != nil) == (i >= 4)
func Code(c *coder, i int) (n int, err error) {
	defer recoverBlock(&err)
	n = c.find(i)
	c.next.n = n
	c.out[i] = 1
	return n, nil
}

// Name writes the memory behind dict with another name, and sets text.
//
//lean:requires c != nil && c.dict != nil
//lean:ensures c != nil
func Name(c *coder, i int) (err error) {
	defer recoverBlock(&err)
	x := c.dict
	x.n = 1
	c.text = nil
	c.out[i] = 1
	return nil
}
