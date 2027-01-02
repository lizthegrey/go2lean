// Package anydefreject has a //lean:trusted function whose contract gives an any to a
// Lean definition. OneField is true for each value of Go, and false for a GoAny.named with
// no fields, so the contract would be a false axiom (issue #1618).
package anydefreject

type Box struct{ N int }

//lean:def (∀ fs, x = GoAny.named "local:anydefreject.Box" fs → fs.length = 1)
func OneField(x any) bool { return true }

//lean:trusted
//lean:ensures OneField(x)
func Check(x any) {}

// A proved contract can use the definition: its proof is for each GoAny.
//
//lean:requires OneField(x)
//lean:ensures true
func Proved(x any) {}

type G[T any] struct{ V T }

// The parameter of the definition is a type parameter, and the call has an any.
//
//lean:def (∀ h : T = GoAny, OneField (h ▸ x))
func Same[T any](x T) bool { return true }

//lean:def (∀ h : T = GoAny, OneField (h ▸ g.V))
func (g G[T]) OK() bool { return true }

//lean:trusted
//lean:ensures Same(x)
func CheckSame(x any) {}

//lean:trusted
//lean:ensures g.OK()
func CheckG(g G[any]) {}

// The axiom of a generic function is for each type, also for GoAny.
//
//lean:trusted
//lean:ensures Same(x)
func CheckT[T any](x T) {}

//lean:trusted
//lean:ensures g.OK()
func CheckGT[T any](g G[T]) {}

// A contract cannot name a type argument.
//
//lean:def (∀ (h : T = GoAny) (x : T), OneField (h ▸ x))
func NoArg[T any]() bool { return true }

//lean:trusted
//lean:ensures NoArg[any]()
func CheckNoArg() {}

//lean:trusted
//lean:ensures NoArg[T]()
func CheckNoArgT[T any](x T) {}

// No any can be in this call.
//
//lean:trusted
//lean:ensures Same(n)
func CheckInt(n int) {}

type H struct{ X any }

//lean:def OneField h.X
func Inside(h H) bool { return true }

// The any is in a field of the parameter.
//
//lean:trusted
//lean:ensures Inside(h)
func CheckField(h H) {}

type Vals []any

//lean:def ∀ x ∈ vs.data, OneField x
func All(vs Vals) bool { return true }

//lean:trusted
//lean:ensures All(vs)
func CheckNamed(vs Vals) {}

type Shape interface{ Area() int }

func (h H) Area() int { return 1 }

//lean:def (match s with | .H h => OneField h.X | _ => True)
func OfShape(s Shape) bool { return true }

// The any is in a field of a case of the interface.
//
//lean:trusted
//lean:ensures OfShape(s)
func CheckShape(s Shape) {}
