// Package anyfieldtrusted has trusted functions that can give an any inside another type:
// the model of an any has no form for each value that Go can put there (issues #867, #1618).
package anyfieldtrusted

type H struct{ X any }

type Vals []any

type Out struct{ Hs []H }

//lean:trusted
func Bare() any { return []int{1} }

//lean:trusted
func Mk() H { return H{[]int{1}} }

//lean:trusted
func MkV() Vals { return Vals{map[string]int{}} }

//lean:trusted
func MkP() *H { return &H{[]int{1}} }

//lean:trusted
func MkOut() (int, Out) { return 1, Out{[]H{{func() {}}}} }

//lean:trusted
func Fill(p *H) { p.X = []int{1} }

//lean:trusted
func FillV(vs Vals) { vs[0] = []int{1} }

//lean:trusted
func Back(f func(H)) { f(H{[]int{1}}) }

//lean:trusted
func MkM() map[string]H { return map[string]H{"a": {[]int{1}}} }
