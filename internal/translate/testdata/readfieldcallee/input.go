package readfieldcallee

// The elements of a //lean:reads field in a call of a function that writes them, keeps
// them or gives them back. No function here is trusted: if one is, the analysis of the
// trusted bodies finds the same calls, so these cases have a package of their own.

type reader struct {
	in []byte //lean:reads
}

//lean:requires b != nil
//lean:ensures b != nil
func (b *reader) init(in []byte) { b.in = in }

//lean:requires b != nil && len(b.in) > 0
//lean:ensures b != nil && result == b.in[0]
func (b *reader) next() byte { return b.in[0] }

func putNine(s []byte) int {
	s[0] = 9
	return 1
}

//lean:ensures true
func (b *reader) WriteInCallee() int { return putNine(b.in) }

// init keeps its argument in the field of q, and the call reads the field of r.
//
//lean:ensures true
func ReadIntoReader(src []byte) byte {
	var r, q reader
	r.in = src
	q.init(r.in)
	return q.next()
}

func tail(s []byte) []byte { return s[1:] }

//lean:ensures true
func (b *reader) CalleeGivesBack() int { return len(tail(b.in)) }

type box struct{ b []byte }

func (x *box) hold(s []byte) { x.b = s }

//lean:ensures true
func CalleeKeeps(src []byte) int {
	var r reader
	var x box
	r.in = src
	x.hold(r.in)
	return len(x.b)
}

// StoreElsewhere puts the slice in a field with no //lean:reads line, and that field can
// write it.
//
//lean:ensures true
func StoreElsewhere(src []byte) int {
	var r reader
	var x box
	r.in = src
	x.b = r.in
	return len(x.b)
}

// f runs a second time after the write, in the defer statement.
//
//lean:ensures true
func LiteralAgain(src []byte) byte {
	var r reader
	f := func() { r.init(src) }
	defer f()
	src[0] = 1
	f()
	return r.next()
}
