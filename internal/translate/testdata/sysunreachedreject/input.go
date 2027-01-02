// Package sysunreachedreject has types of a concurrent program that reachable
// sequential code names too: a type with no model is an error.
package sysunreachedreject

type byParam struct{ c chan int }

type byField struct{ c chan int }

type holder struct{ f byField }

type byVar struct{ c chan int }

type byHelper struct{ c chan int }

type byDef struct{ c chan int }

type unused struct{ c chan int }

func (u unused) no() int { return 1 }

var v byVar

func helper(h *byHelper) int { return 1 }

//lean:system
func Run() {
	done := make(chan int, 1)
	a := &byParam{c: done}
	a.c <- 1
	<-a.c
	b := &byField{c: done}
	b.c <- 1
	<-b.c
	c := &byVar{c: done}
	c.c <- 1
	<-c.c
	d := &byHelper{c: done}
	d.c <- 1
	<-d.c
	e := &byDef{c: done}
	e.c <- 1
	<-e.c
	f := &unused{c: done}
	f.c <- 1
	<-f.c
}

//lean:ensures result == 1
func Param(p *byParam) int { return 1 }

//lean:ensures result == 1
func Field(h *holder) int { return 1 }

//lean:ensures result == 1
func Var() int {
	_ = v
	return 1
}

//lean:ensures result == 1
func Helper() int { return helper(nil) }

//lean:def fun _ => pure (sizeOf (default : byDef)).toInt64
func Def() int { return 1 }
