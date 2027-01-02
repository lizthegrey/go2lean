package varshift

// Shifts by a variable count of a value that is read with an action: Lean
// does not lift an action out of the branches of an if.

type R struct {
	v uint64
	i int32
	n uint8
}

//lean:requires r != nil
func (r *R) load() uint64 { return r.v }

//lean:requires r != nil
func Field(r *R, n uint8) uint64 { return r.v >> n }

//lean:requires r != nil
func Call(r *R, n uint8) uint64 { return r.load() << n }

//lean:requires r != nil
func Both(r *R) int32 { return r.i >> r.n }

// Plain has no action, so its model has no function.
func Plain(v uint64, n uint8) uint64 { return v >> n }

// Elem shifts an element, also by more than its width.
//
//lean:requires len(a) > 0
func Elem(a []uint64, n uint8) uint64 { return a[0] >> n }

//lean:requires len(a) > 0
func SignedElem(a []int32, n uint8) int32 { return a[0] >> n }

//lean:ensures 0 <= result && result < 8
func count(n int) int { return n & 7 }

// AssignCall shifts in an assignment, by a conversion of a call.
//
//lean:requires len(a) > 0
func AssignCall(a []int, n int) { a[0] <<= uint(count(n)) }

// AssignElem has the count in another element.
//
//lean:requires len(a) > 1
func AssignElem(a []uint32) { a[0] >>= a[1] }
