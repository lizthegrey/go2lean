// Package arraylenmissing has contracts with len(a) of an array a that can be
// missing: behind a nil pointer, or at an index out of range. Go makes the len a
// constant there too, so the contracts have it as well as the size of the array
// in the model, which is 0 (issue #1262).
package arraylenmissing

type table struct{ a [4]int }

// The ensures of these functions is false, and must have no proof.

//lean:ensures p != nil || len(*p) == 0
func Pointer(p *[4]int) {}

//lean:ensures p != nil || len(p[0]) == 0
func Nested(p *[2][3]int) {}

//lean:ensures t != nil || len(t.a) == 0
func Field(t *table) {}

//lean:ensures len(xs) > 0 || len(xs[0]) == 0
func Element(xs [][4]int) {}

//lean:ensures p != nil || len(old(*p)) == 0
func Old(p *[4]int) {}

// If p is nil, the condition before the ==> is true in Go and false in the model.
//
//lean:ensures len(*p) == 4 ==> p != nil
func Before(p *[4]int) {}

//lean:ensures !(len(*p) == 4) || p != nil
func Not(p *[4]int) {}

// len(*p) == 4 says nothing more with the constant, so the contract stays short.
//
//lean:requires p != nil && len(*p) == 4 && 0 <= i && i < len(*p)
//lean:ensures result == p[i]
func Read(p *[4]int, i int) int { return p[i] }

//lean:requires p != nil && len(*p) == 4
//lean:ensures len(*p) == len(old(*p))
//lean:ensures p[0] == 1 ==> p != nil && len(*p) == 4 || p[0] == 2
func Implied(p *[4]int) { p[0] = 1 }

// An array in a variable or in a field of one is there.
//
//lean:requires i < len(a) && i < len(t.a)
//lean:ensures len(a) == len(old(a))
func Present(a [4]int, t table, i int) {}

// The contract of a trusted function is an axiom. Its ensures is true in Go for a
// nil pointer too, so it must be true in the model: a false one proves anything.

//lean:trusted
//lean:ensures len(*p) == 4
func TrustedPointer(p *[4]int) {}

//lean:trusted
//lean:on_panic len(*p) == 4
func TrustedPanic(p *[4]int) {}

//lean:trusted
//lean:ensures len(t.a) == 4
func TrustedField(t *table) {}

//lean:trusted
//lean:ensures forall i int :: 0 <= i && i < 9 ==> len(xs[i]) == 4
func TrustedElements(xs [][4]int) {}

//lean:trusted
//lean:ensures len(old(*p)) == len(*p)
func TrustedOld(p *[4]int) { p[0] = 1 }

//lean:trusted
//lean:ensures p != nil && len(p[1]) == 4
func TrustedNested(p *[2][4]int) {}

// The ensures is false, and must have no proof.
//
//lean:ensures result == 1
func CallTrusted() int {
	TrustedPointer(nil)
	TrustedField(nil)
	TrustedElements(nil)
	TrustedOld(nil)
	return 0
}
