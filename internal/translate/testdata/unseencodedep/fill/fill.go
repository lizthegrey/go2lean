// Package fill has a function value that writes a function to memory of its argument.
package fill

// Hook has a function in a field.
type Hook struct{ F func([]byte) }

// It sets the field.
var It = func(h *Hook) { h.F = func(b []byte) { b[0] = 7 } }
