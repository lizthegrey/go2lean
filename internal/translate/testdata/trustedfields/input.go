// Package trustedfields has //lean:trusted functions that write only the fields
// of a struct, so the call does not write the elements of a slice in it that has
// a second name.
package trustedfields

type decoder struct {
	dict []byte
	out  []byte
	prev [3]int
	size int
}

//lean:trusted
//lean:requires s != nil && len(out) > 0
//lean:ensures s != nil && len(s.dict) == len(old(s).dict) && len(out) == len(old(out)) && 0 <= result
func (s *decoder) decode(hist, out []byte) int {
	s.size += len(hist)
	s.prev[0], s.prev[s.size&1] = s.prev[1], 1
	s.out = nil
	out[0] = 0
	return 0
}

// Decode gives the call two names of the dictionary.
//
//lean:requires s != nil
//lean:ensures 0 <= result
func (s *decoder) Decode(hist []byte) int {
	if len(s.dict) > 0 {
		hist = s.dict
	}
	out := make([]byte, 8)
	n := s.decode(hist, out)
	return n
}

// After reads one of the names after the call.
//
//lean:requires s != nil && len(s.dict) > 0
//lean:ensures result == old(s).dict[0]
func (s *decoder) After(out []byte) byte {
	hist := s.dict
	if len(out) > 0 {
		s.decode(hist, out)
	}
	return hist[0]
}
