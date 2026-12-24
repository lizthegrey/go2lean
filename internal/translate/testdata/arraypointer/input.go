// Package arraypointer indexes arrays through a pointer (issue #959): p[i] is
// (*p)[i].
package arraypointer

// Read reads an element.
//
//lean:requires p != nil
//lean:ensures result == int(p[2])
func Read(p *[4]uint16) int { return int(p[2]) }

// Write writes an element: the caller gets the new array.
//
//lean:requires p != nil && 0 <= i && i < 4
//lean:ensures p[i] == 5
func Write(p *[4]uint16, i int) { p[i] = 5 }

// Update has the other forms of an assignment.
//
//lean:requires p != nil
func Update(p *[4]uint32, h uint32) {
	p[h&3] |= 1 << (h % 32)
	p[0]++
	p[1], p[2] = p[2], p[1]
}

// Maybe writes only if there is an array.
func Maybe(p *[4]uint16) {
	if p != nil {
		p[0] = 1
	}
}

// Caller has a local array.
//
//lean:ensures result == 5
func Caller() int {
	var a [4]uint16
	Write(&a, 1)
	Maybe(nil)
	return int(a[1])
}

// Nil panics.
//
//lean:may_panic
func Nil() int {
	var p *[4]uint16
	return int(p[0])
}

// T has a pointer to an array, and an array of arrays.
type T struct {
	p    *[4]int
	rows [2][3]int
}

// Field goes through two pointers.
//
//lean:requires t != nil && t.p != nil
func Field(t *T) int {
	t.p[1] = 3
	return t.p[1]
}

// Rows writes an element of an element.
//
//lean:requires r != nil
func Rows(r *[2][3]int) { r[1][2] = 4 }

// Loop reads in a loop condition.
//
//lean:requires p != nil
func Loop(p *[4]int) int {
	n := 0
	//lean:invariant 0 <= n && n <= 4
	//lean:decreases 4 - n
	for n < 4 && p[n] > 0 {
		n++
	}
	return n
}
