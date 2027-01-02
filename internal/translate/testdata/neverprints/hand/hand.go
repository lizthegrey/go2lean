// Package hand gives a value back in an interface with a method that prints it.
package hand

import "fmt"

type Shower interface{ Show() string }

type s struct{ x any }

//lean:trusted
func (a s) Show() string { return fmt.Sprint(a.x) }

//lean:trusted
func Mk(x any) Shower { return s{x} }

//lean:trusted
func Mks(x any) []Shower { return []Shower{s{x}} }

type W struct{ S Shower }

//lean:trusted
func MkW(x any) W { return W{s{x}} }

//lean:trusted
func Fill(v *Shower, x any) { *v = s{x} }

type G[T any] struct{ X T }

//lean:trusted
func (g G[T]) Show() string { return fmt.Sprint(g.X) }

//lean:trusted
func MkG[T any](x T) Shower { return G[T]{x} }

type e struct{ x any }

//lean:trusted
func (a e) Error() string { return fmt.Sprint(a.x) }

//lean:trusted
func MkErr(x any) error { return e{x} }
