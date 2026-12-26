// Package trustedfieldsreject has //lean:trusted functions that can write the
// elements of a slice in a struct, and a call that gets a second name of it.
package trustedfieldsreject

type decoder struct {
	dict []byte
	size int
}

//lean:trusted
//lean:requires s != nil && len(s.dict) > 0
//lean:ensures s != nil && result == old(hist)[0]
func (s *decoder) element(hist []byte) byte {
	s.dict[0] = 1
	return hist[0]
}

//lean:trusted
//lean:requires s != nil && len(s.dict) > 0
//lean:ensures s != nil && result == old(hist)[0]
func (s *decoder) local(hist []byte) byte {
	s.size = 1
	d := s
	d.dict[0] = 1
	return hist[0]
}

//lean:trusted
//lean:requires s != nil && len(s.dict) > 0
//lean:ensures s != nil && result == old(hist)[0]
func (s *decoder) address(hist []byte) byte {
	s.size = 1
	d := &s.dict
	(*d)[0] = 1
	return hist[0]
}

//lean:trusted
//lean:requires s != nil && len(s.dict) > 0
//lean:ensures s != nil && result == old(hist)[0]
func (s *decoder) literal(hist []byte) byte {
	s.size = 1
	func() { s.dict[0] = 1 }()
	return hist[0]
}

//lean:trusted
//lean:requires s != nil && len(s.dict) > 0
//lean:ensures s != nil && result == old(hist)[0]
func (s *decoder) builtin(hist []byte) byte {
	s.size = 1
	clear(s.dict)
	return hist[0]
}

//lean:requires s != nil && len(s.dict) > 0
func (s *decoder) Element() byte {
	hist := s.dict
	r := s.element(hist)
	return r
}

//lean:requires s != nil && len(s.dict) > 0
func (s *decoder) Local() byte {
	hist := s.dict
	r := s.local(hist)
	return r
}

//lean:requires s != nil && len(s.dict) > 0
func (s *decoder) Address() byte {
	hist := s.dict
	r := s.address(hist)
	return r
}

//lean:requires s != nil && len(s.dict) > 0
func (s *decoder) Literal() byte {
	hist := s.dict
	r := s.literal(hist)
	return r
}

//lean:requires s != nil && len(s.dict) > 0
func (s *decoder) Builtin() byte {
	hist := s.dict
	r := s.builtin(hist)
	return r
}
