package heaptimereject

import "time"

//lean:heap
type E struct {
	At time.Time
	N  *E
}

//lean:heap
type L struct {
	Loc *time.Location
	N   *L
}

//lean:heap
type M struct {
	ByTime map[time.Time]int
	T      *time.Timer
	N      *M
}

//lean:heap
type P struct {
	At *time.Time
	N  *P
}

func Eq(a, b *E) bool { return a.At == b.At }

func EqNode(a, b *E) bool { return *a == *b }

func Addr(a *E) *time.Time { return &a.At }

func Parse(a *E, b []byte) error { return a.At.UnmarshalText(b) }

func Loc(a *E) *time.Location { return a.At.Location() }
