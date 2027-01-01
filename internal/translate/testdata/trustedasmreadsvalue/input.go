// Package trustedasmreadsvalue has code that can run a function with a //lean:reads
// line where no proof shows that the call keeps to its requires lines. next can write
// src in each of these calls.
package trustedasmreadsvalue

//lean:trusted
//lean:reads src
//lean:requires 0 <= i && i <= len(src)
//go:noescape
func next(src []byte, i int)

//lean:requires 0 <= i && i <= len(src)
func helper(src []byte, i int) { next(src, i) }

//lean:trusted
//lean:requires 0 < len(src)
func wrap(src []byte) { next(src, -1) }

//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func Wrap(src []byte) { wrap(src) }

//lean:trusted
//lean:requires 0 < len(src)
func wrapHelper(src []byte) { helper(src[:1:len(src)], -1) }

//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func WrapHelper(src []byte) { wrapHelper(src) }

//lean:trusted
func call(f func(i int)) { f(-1) }

//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func Literal(src []byte) { call(func(i int) { helper(src, i) }) }

//lean:trusted
//lean:requires 0 < len(src)
func callWith(f func(src []byte, i int), src []byte) { f(src, -1) }

//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func Value(src []byte) { callWith(next, src) }

type reader interface{ read(src []byte, i int) }

type part struct{ n int }

//lean:requires 0 <= i && i <= len(src)
func (p part) read(src []byte, i int) { next(src, i) }

//lean:trusted
//lean:requires 0 < len(src)
func callRead(r reader, src []byte) { r.read(src, -1) }

//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func Interface(src []byte) { callRead(part{1}, src) }

var table [1]byte

var marks [1]byte

var known [1]byte

var first [1]byte

var plain [1]byte

//lean:requires 0 <= i && i <= 1
func useTable(i int) { next(table[:], i) }

//lean:trusted
func spoil() { useTable(-1) }

// Table has a false contract if spoil writes table.
//
//lean:ensures result == 0
func Table() byte {
	spoil()
	return table[0]
}

//lean:requires 0 <= i && i <= 1
func useMarks(i int) int {
	next(marks[:], i)
	return 1
}

// The first value of a variable that no contract reaches is code too.
var _ = useMarks(-1)

//lean:ensures result == 0
func Marks() byte { return marks[0] }

//lean:requires 0 <= i && i <= 1
func useKnown(i int) { next(known[:], i) }

// Known has no such call in this package, but code that go2lean does not see can make it.
//
//lean:ensures result == 0
func Known() byte {
	useKnown(1)
	return known[0]
}

// Only the first value names first.
var _ = func() int {
	helper(first[:], -1)
	return 0
}()

//lean:ensures result == 0
func First() byte { return first[0] }

var made int

func setMade(n int) { made = n }

// The write of helper gets into made with no name of its memory.
func init() {
	b := []byte{0}
	helper(b, -1)
	setMade(int(b[0]))
}

//lean:trusted
//lean:requires 0 < len(src)
func wrapFar(src []byte) { tick(); far(src) }

// tick is in each function of the chain, so that only next is new to its callers.
//
//go:noescape
func tick()

func far(src []byte) { tick(); farther(src) }

func farther(src []byte) { tick(); farthest(src) }

func farthest(src []byte) { tick(); next(src, -1) }

//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func WrapFar(src []byte) { wrapFar(src) }

// Plain is fine: nothing gives plain to next.
//
//lean:ensures result == 0
func Plain() byte { return plain[0] }

// Panics has the error one time.
//
//lean:may_panic
//lean:requires 0 < len(src)
//lean:ensures src[0] == old(src)[0]
func Panics(src []byte) {
	f := next
	f(src, -1)
}
