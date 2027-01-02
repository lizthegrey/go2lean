// Package ifacetrustedchain has a //lean:trusted function that gives a value with no
// case to another one, which gives it to a function with a contract (issue #1768).
package ifacetrustedchain

type D interface{ Do() int }

type K struct{}

func (K) Do() int { return 1 }

type L []int

func (l L) Do() int { return 2 }

//lean:requires d != nil
//lean:ensures result == 1
func F(d D) int { return d.Do() }

//lean:trusted
//lean:ensures true
func Chain(d D) int { return F(d) }

//lean:trusted
//lean:ensures true
func Chained() int { return Chain(L{1}) }
