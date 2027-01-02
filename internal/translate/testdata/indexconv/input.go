// Package p writes elements at indexes of integer types other than int.
package p

type T struct {
	A [256]uint16
	S []uint16
	M map[uint32]int
}

type Idx uint16

//lean:requires t != nil && len(t.A) == 256 && len(t.S) == 256
func Put(t *T, a uint8, b uint32, c Idx, d int8, e int) {
	t.A[a] = 1
	t.S[b&7]++
	t.A[c&0xff] |= 2
	if d >= 0 {
		t.S[d] = 3
	}
	if 0 <= e && e < 256 {
		t.A[e] = 4
	}
	t.A[3] = 5
	t.M = map[uint32]int{}
	t.M[b] = 6
}

//lean:requires len(s) == 256
func PutSlice(s []uint16, a uint8) uint16 {
	s[a], s[a^1] = s[a^1], s[a]
	return s[a]
}

type Row struct{ C [4]byte }

//lean:requires len(r) == 256 && (forall i int :: 0 <= i && i < 256 ==> len(r[i].C) == 4)
func PutNested(r []Row, a uint8, b uint16) { r[a].C[b&3] = 1 }
