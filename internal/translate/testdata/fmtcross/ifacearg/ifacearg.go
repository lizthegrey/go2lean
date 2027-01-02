// Package ifacearg gives its interfaces to the generic code of another package, which makes
// a value of them with no case (issue #1768). ISame gets only values that it has.
package ifacearg

import "example.com/fmtcross/depifacearg"

type K struct{}

func (K) Do() int { return 1 }

type L []int

func (l L) Do() int { return 2 }

func wait() {
	c := make(chan int, 1)
	c <- 1
	<-c
}

type ITo interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FTo(d ITo) int { return d.Do() }

func To() int { wait(); return FTo(depifacearg.To[ITo](L{1})) }

type IBox interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FBox(d IBox) int { return d.Do() }

func Box() int { wait(); return FBox(depifacearg.Box[IBox]{X: L{1}}.Get()) }

type ISame interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FSame(d ISame) int { return d.Do() }

func Same() int { wait(); return FSame(depifacearg.Same[ISame](K{})) }
