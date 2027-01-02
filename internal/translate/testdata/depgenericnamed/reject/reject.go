// Package reject has the uses of the generic types of package named that are
// errors.
package reject

import "example.com/depgenericnamed/named"

type P struct{ X int }

// In Go the write of y is seen through x.
func Shared() int {
	x := named.Mapper[string, int]{}
	y := x.Set("a", 1)
	y.Set("b", 2)
	return x.Get("b")
}

func ArrayArg(m map[string][2]int) int { return named.Mapper[string, [2]int](m).Get("a")[1] }

func FloatKey(k float64) int { return named.Mapper[float64, int]{k: 1}.Get(k) }

func PointerKey(m named.Mapper[*P, int], p *P) int { return m.Get(p) }

func PointerElem(m named.Mapper[string, *P]) int { return len(m) }

func Phantom(p named.Phantom[string]) int { return len(p) }
