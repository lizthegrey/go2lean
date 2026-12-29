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
