// Package generic asserts the error of a caller to a type parameter.
package generic

var err error

func Keep(e error) { err = e }

type Poker interface{ Poke() }

func as[T any](x any) T { return x.(T) }

func Touch() { as[Poker](err).Poke() }
