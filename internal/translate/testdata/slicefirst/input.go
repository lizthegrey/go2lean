// Package slicefirst compares the addresses of the first elements of two slices
// (issue #1380): the result is an input (Std.sameFirst). If it is true, the slices
// have the same elements, up to the smaller length.
package slicefirst

// Same tells if a and b are the same slice.
//
//lean:ensures result ==> len(a) == len(b) && (forall i int :: 0 <= i && i < len(a) ==> a[i] == b[i])
func Same(a, b []byte) bool {
	return len(a) > 0 && len(a) == len(b) && &a[0] == &b[0]
}

// Differ has != and needs no condition on the lengths.
//
//lean:requires len(a) > 0 && len(b) > 0
//lean:ensures a[0] != b[0] ==> result
func Differ(a, b []string) bool { return &a[0] != &(b[0]) }

// Empty panics for an empty slice.
//
//lean:ensures true
//lean:on_panic len(a) == 0 || len(b) == 0
func Empty(a, b []int) bool { return &a[0] == &b[0] }

// Find compares in the condition of a loop.
//
//lean:requires len(b) > 0
//lean:ensures result <= len(a)
func Find(a, b []uint16) int {
	n := 0
	//lean:invariant 0 <= n && n <= len(a)
	//lean:decreases len(a) - n
	for n < len(a) && &a[n:][0] != &b[0] {
		n++
	}
	return n
}

// Index holds the sum of the elements of data.
type Index struct {
	//lean:reads
	data []byte
	sum  int
}

func sum(data []byte) int {
	s := 0
	for _, x := range data {
		s += int(x)
	}
	return s
}

// load computes the sum, unless it has the one of the same slice.
//
//lean:requires x != nil
//lean:ensures forall i int :: 0 <= i && i < len(data) && i < len(x.data) ==> x.data[i] == data[i]
func (x *Index) load(data []byte) {
	if len(data) == 0 || len(x.data) == len(data) && &x.data[0] == &data[0] {
		return
	}
	x.data, x.sum = data, sum(data)
}

// Total loads one slice two times.
//
//lean:ensures true
func Total(n uint8) int {
	data := make([]byte, n)
	var x Index
	x.load(data)
	x.load(data)
	return x.sum
}
