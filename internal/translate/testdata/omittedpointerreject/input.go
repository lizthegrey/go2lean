// Package omittedpointerreject has the uses of a struct with a field that has no model, where a
// pointer to the struct implements an interface of the package (issue #1566). Go can see the field
// in each of them.
package omittedpointerreject

import "fmt"

type S struct {
	n    int
	kids map[string]*S
}

func (s *S) Size() int { return s.n }

type Sizer interface{ Size() int }

func Conv(s *S) int {
	var i Sizer = s
	return i.Size()
}

func Arg(i Sizer) int { return i.Size() }

func Call(s *S) int { return Arg(s) }

func Result(s *S) Sizer { return s }

func Switch(i Sizer) int {
	switch x := i.(type) {
	case *S:
		return x.n
	}
	return 0
}

func Assert(i Sizer) bool {
	_, ok := i.(*S)
	return ok
}

func Any(s *S) any { return s }

func AnyValue(s S) any { return s }

func Print(s *S) string { return fmt.Sprint(s) }

func Same(s, t *S) bool { return s == t }

func Field(s *S) int { return len(s.kids) }

func Literal() S { return S{1, nil} }

func Elems(s *S) []Sizer { return []Sizer{s} }

// The struct itself implements the interface: it is left out as a whole.

type V struct {
	n    int
	kids map[string]*V
}

func (v V) Width() int { return v.n }

type Wide interface{ Width() int }

func GetV(v *V) int { return v.n }

// An error can be a pointer.

type E struct {
	n    int
	kids map[string]*E
}

func (e *E) Error() string { return "e" }

func GetE(e *E) int { return e.n }

// A struct that embeds the pointer implements the interface, with the field in it.

type P struct {
	n    int
	kids map[string]*P
}

func (p *P) Depth() int { return p.n }

type Em struct{ *P }

type Deep interface{ Depth() int }

func GetP(p *P) int { return p.n }

func Embedded(d Deep) int { return d.Depth() }
