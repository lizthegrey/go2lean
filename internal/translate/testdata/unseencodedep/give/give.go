// Package give runs and gives function values for the packages next to it.
package give

// Call gives b to f.
func Call(f func([]byte), b []byte) {
	if f != nil {
		f(b)
	}
}

// Get gives a function that its caller does not see.
//
//lean:trusted
func Get() func([]byte) { return func(s []byte) { _ = len(s) } }

// Fill writes its argument.
func Fill(b []byte) { b[0] = 7 }

// Size only reads it.
func Size(b []byte) int { return len(b) }

// Left gives a function that writes its argument. It is left out of the model.
func Left() func([]byte) {
	_ = make(chan [3]func())
	return func(b []byte) { b[0] = 7 }
}

// Run gives such a function to g. It is left out of the model.
func Run(g func(func([]byte))) {
	_ = make(chan [3]func())
	g(func(b []byte) { b[0] = 7 })
}

// Var has such a function.
var Var = func(b []byte) { b[0] = 7 }

// Chain gives the function of Hidden, which is after it. It is left out of the model.
func Chain() func([]byte) {
	_ = make(chan [3]func())
	return Hidden()
}

// Hidden gives the function of Var. It is left out of the model.
func Hidden() func([]byte) {
	_ = make(chan [3]func())
	return Var
}

// Hook has a function in a field.
type Hook struct {
	F func([]byte)
	N int
}

// Hooks has one behind a pointer.
type Hooks struct{ P *Hook }

// Len gives no function.
func (h Hook) Len() int { return h.N }

// Fill writes the field.
func (h *Hook) Fill() { h.F = Fill }

// New gives such a value.
func New() Hook { return Hook{Fill, 1} }

// The functions are in a part of these.
var (
	Tab      = []func([]byte){Fill}
	Arr      = [1]func([]byte){Fill}
	St       = Hook{Fill, 1}
	Any  any = Fill
	Make     = func() func([]byte) { return Fill }
)

// As gives the T in x.
func As[T any](x any) T { return x.(T) }

// Put writes the field behind its argument.
func Put(h Hooks) { h.P.F = Fill }

// Run2 calls a method of its argument.
func Run2[P interface{ Fill() }](p P) { p.Fill() }

// Set writes the T in x.
func Set[T any](p *T, x any) { *p = x.(T) }

// Reg has the last value of Add, and FillReg writes it.
var Reg Hooks

// Add keeps p.
func (h *Hooks) Add(p *Hook) { h.P = p }

// FillReg writes the field of the value in Reg.
func FillReg() { Reg.P.Fill() }

// Sizer gives no function.
type Sizer interface{ Len() int }

// Mk gives one.
func Mk() Sizer { return St }

// Twice gives a number.
func Twice(n int) int { return 2 * n }

// Box is a generic type.
type Box[T any] struct{ V T }

// Get gives a function that writes its argument. It is left out of the model.
func (b Box[T]) Get() func([]byte) {
	_ = make(chan [3]func())
	return Fill
}

// Unbox gives the function of Box.Get. It is left out of the model.
func Unbox() func([]byte) {
	_ = make(chan [3]func())
	return Box[int]{}.Get()
}
