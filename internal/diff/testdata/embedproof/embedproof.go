// Package embedproof has structs with an embedded error or pointer (issue #1630).
// The contract of each function Bad… is false.
package embedproof

import "errors"

// wrap is an error through its embedded error, as withStack of pkg/errors.
type wrap struct {
	error
	n int
}

//lean:requires w != nil
func (w *wrap) Unwrap() error { return w.error }

// split has the shape of wrap with a named field.
type split struct{ err error }

//lean:requires s.err != nil
func (s split) Error() string { return s.err.Error() }

//lean:requires s != nil
func (s *split) Unwrap() error { return s.err }

// Wrap makes the error only if it has one to embed.
//
//lean:ensures (result == nil) == (e == nil)
func Wrap(e error) error {
	if e == nil {
		return nil
	}
	return &wrap{e, 1}
}

//lean:ensures (result == nil) == (e == nil)
func Split(e error) error {
	if e == nil {
		return nil
	}
	return &split{e}
}

//lean:requires e != nil
//lean:ensures true
func Text(e error) string { return e.Error() }

// BadWrap embeds an error that can be nil.
//
//lean:ensures true
func BadWrap(e error) error { return &wrap{e, 1} }

//lean:ensures true
func BadNil() error { return &wrap{nil, 1} }

//lean:may_panic
//lean:ensures true
func BadPanic() error { return &wrap{n: 1} }

// WrapText is the text of an error through its embedded one.
//
//lean:requires len(s) < 1000
//lean:ensures true
func WrapText(s string) string { return Wrap(errors.New(s + "!")).Error() }

type num struct{ n int }

//lean:ensures p == nil ==> result == 7
//lean:ensures p != nil ==> result == p.n
func (p *num) Get() int {
	if p == nil {
		return 7
	}
	return p.n
}

func (p *num) Set(n int) {
	if p != nil {
		p.n = n
	}
}

func (p num) Val() int { return p.n }

//lean:requires p != nil
func (p *num) Twice() int { return p.n + p.n }

type holder struct {
	*num
	k int
}

// own hides the method of its embedded pointer.
type own struct{ *num }

func (own) Get() int { return 2 }

type getter interface{ Get() int }

type valuer interface{ Val() int }

// NilMethod calls a method with a nil embedded pointer: Go does not panic.
//
//lean:ensures result == 7
func NilMethod() int { return holder{}.Get() }

// BadNilVal needs the value of a nil pointer.
//
//lean:ensures true
func BadNilVal() int { return holder{}.Val() }

//lean:ensures true
func NilIface() int {
	var g getter = holder{}
	return g.Get()
}

//lean:ensures true
func BadNilIfaceVal() int {
	var v valuer = holder{}
	return v.Val()
}

//lean:requires n < 1000
//lean:ensures result == n + 1
func Field(n int) int {
	h := holder{&num{n}, 1}
	return h.n + h.k
}

//lean:ensures true
func SetGet(n int) int {
	h := &holder{&num{n}, 1}
	h.Set(n + 2)
	if h.num == nil {
		return 0
	}
	return h.Get() + h.Val()
}

//lean:ensures true
func BadTwice() int { return holder{}.Twice() }

//lean:ensures true
func Own() int {
	o := own{&num{5}}
	return o.Get()*10 + o.num.Get()
}

//lean:ensures true
func Implements(n int) int {
	var x any = holder{&num{n}, 1}
	if g, ok := x.(getter); ok {
		return g.Get()
	}
	return -1
}

//lean:ensures !result
func BadImplements() bool {
	var x any = holder{}
	_, ok := x.(getter)
	return ok
}
