// Package input has contracts that change a value of a type parameter.
package input

type position interface{ uint16 | int32 }

type table[T position] struct{ last []T }

// narrow: a uint16 is not always an int16.
//
//lean:ensures int16(result) > 0
func (t table[T]) narrow(x T) T { return x }

// unsigned: an int32 is not always a uint64.
//
//lean:ensures uint64(result) > 0
func (t table[T]) unsigned(x T) T { return x }

// toParam converts to the parameter.
//
//lean:ensures T(n) == result
func (t table[T]) toParam(x T, n int) T { return x }
