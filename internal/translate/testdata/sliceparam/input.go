// Package sliceparam gives slice and map parameters a new value from a field, in
// a function that writes other memory. The parameter is then a variable of the
// function alone, as a local is.
package sliceparam

type R struct {
	n  int
	in []byte
}

func (r *R) close() { r.n = 0 }

type T struct{ n int }

func (t *T) set() { t.n = 9 }

type S struct {
	dict, out []byte
	n         int
	br        *R
	items     []T
	m         map[int]int
}

func use(b []byte) int {
	if len(b) > 0 {
		return int(b[0])
	}
	return -1
}

//lean:requires s != nil
//lean:ensures 0 < len(old(s.dict)) ==> result == int(old(s.dict)[0])
//lean:ensures len(old(s.dict)) == 0 && len(hist) == 0 ==> result == -1
func (s *S) Dict(hist []byte) int {
	if len(s.dict) > 0 {
		hist = s.dict
	}
	s.n = 0
	return use(hist)
}

//lean:requires s != nil
func (s *S) Drop(hist []byte) int {
	hist = s.dict
	s.dict = nil
	return use(hist) + len(s.dict)
}

//lean:requires s != nil
func (s *S) Map(m map[int]int) int {
	m = s.m
	s.n = 9
	return m[1]
}

// raw gives s.out, or new memory.
//
//lean:trusted
//lean:requires s != nil
//lean:ensures s != nil && (s.br == nil) == (old(s.br) == nil) && len(result) == k
func (s *S) raw(k int) []byte {
	s.n = 1
	return make([]byte, k)
}

// Close calls a method that writes only fields, while a slice of a trusted
// function is in use.
//
//lean:requires s != nil && s.br != nil && 0 <= k
//lean:ensures result == k
func (s *S) Close(k int) int {
	out := s.raw(k)
	s.br.close()
	return len(out)
}
