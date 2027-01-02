// Package anydefargreject gives a //lean:def function a value that a contract cannot convert
// to the interface of its parameter.
package anydefargreject

type E struct{ c int }

func (E) Error() string { return "e" }

type P struct{ X int }

type Shape interface{ Area() int }

func (p P) Area() int { return p.X }

//lean:def x = x
func refl(x any) bool { return true }

//lean:def e.isSome = true
func fails(e error) bool { return e != nil }

//lean:def s = s
func shape(s Shape) bool { return true }

//lean:requires refl(xs)
func Slice(xs []error) {}

//lean:requires refl(p)
func Pointer(p *P) {}

//lean:requires refl(f)
func Array(f [2]int) {}

//lean:requires refl(e)
func ErrorType(e E) {}

//lean:requires fails(e)
func ToError(e E) {}

//lean:requires shape(p)
func ToShape(p P) {}

// The contract of a trusted function gives no definition an any, also not a constant.
//
//lean:trusted
//lean:requires refl(nil)
func Trusted() {}

//lean:def x = x
func ofMap(x map[string]int, y []int) bool { return true }

//lean:requires ofMap(nil, xs)
func NilMap(xs []int) {}

//lean:requires ofMap(m, nil)
func NilSlice(m map[string]int) {}
