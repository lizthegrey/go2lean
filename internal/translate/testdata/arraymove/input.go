// Package arraymove puts a slice of a local array in a struct that then
// owns it: nothing names the array after that.
package arraymove

import "errors"

type byteReader struct {
	b   []byte
	off int
}

//lean:requires b != nil && 0 <= b.off && b.off < 1<<40 && 0 <= n && n < 1<<40
//lean:ensures b != nil && len(b.b) == len(old(b.b)) && b.off == old(b.off) + n
func (b *byteReader) advance(n int) { b.off += n }

func (b byteReader) remain() int { return len(b.b) - b.off }

type dec struct{ n int }

//lean:requires s != nil && b != nil && 0 <= b.off && b.off <= len(b.b) && len(b.b) < 1<<40
//lean:ensures s != nil && b != nil && len(b.b) == len(old(b.b)) && old(b.off) <= b.off && b.off <= len(b.b)
//lean:decreases 4 - (len(b.b) - b.off)
func (s *dec) read(b *byteReader) error {
	if r := b.remain(); r < 4 {
		var buf [4]byte
		//lean:invariant 0 <= i && i <= r
		//lean:decreases r - i
		for i := 0; i < r; i++ {
			buf[i] = b.b[b.off+i]
		}
		pb := byteReader{b: buf[:]}
		if err := s.read(&pb); err != nil {
			return err
		}
		if pb.off > r {
			return errors.New("corrupt")
		}
		b.advance(pb.off)
		return nil
	}
	s.n = int(b.b[b.off+3])
	b.advance(4)
	return nil
}

// Var has the literal in a var declaration, in a loop that declares the array.
//
//lean:ensures true
func Var(n int) int {
	s := 0
	//lean:invariant 0 <= i
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		var buf [8]byte
		buf[1] = byte(i)
		var x = byteReader{off: 1, b: buf[:]}
		s = x.remain()
	}
	return s
}

// Part moves a part of the array, which nothing names after that.
//
//lean:ensures result == v
func Part(v byte) byte {
	var buf [4]byte
	buf[1] = v
	x := byteReader{b: buf[1:]}
	return x.b[0]
}
