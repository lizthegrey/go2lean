// Package use gives a value whose String method writes N to code that prints it, or that makes a
// value that other code prints.
package use

import (
	"example.com/neverprints/chain"
	"example.com/neverprints/keep"
	"example.com/neverprints/lib"
)

var N int

type Bad int

func (b Bad) String() string { N++; return "bad" }

type BadE struct{ X int }

func (e BadE) Error() string { N++; return "bad" }

func Direct() int { _ = lib.Show(Bad(1)); return N }

func Method() int { _ = lib.Text(BadE{1}); return N }

func Passed() int { _ = lib.Pass(Bad(1)); return N }

func Chain() int { _ = chain.Show(Bad(1)); return N }

func Made() int { _ = lib.Mk(Bad(1)).Show(); return N }

func Kept() int { g := lib.Mk(Bad(1)); _ = g.Show(); return N }

func NoField() int { _ = lib.MkTag(Bad(1)).Show(); return N }

func Held() int { _ = lib.Hold(Bad(1)).Show(); return N }

func Filled() int { var h lib.H; lib.Fill(&h, Bad(1)); _ = h.Show(); return N }

func Given() int { _ = lib.Show(lib.Id(Bad(1))); return N }

func Callback() int { _ = lib.Apply(lib.Shower(), Bad(1)); return N }

func show(x any) string { return lib.Show(x) }

func Own() int { _ = lib.Apply(show, Bad(1)); return N }

func Loop() int {
	l := &lib.L{}
	l.Add(Bad(1))
	lib.Each(l, func(x any) { _ = lib.Show(x) })
	return N
}

func Variable() int { keep.Put(Bad(1)); _ = keep.Show(); return N }

func Pointer() int { keep.Set(Bad(1)); return N }

func Through() int { keep.SetIn(Bad(1)); return N }

func Channel() int { keep.Send(Bad(1)); return N }

func Later() int { keep.Later(Bad(1)); return N }

func Recovered() int { _ = lib.Safe(func() int { return lib.Boom(Bad(1)) }); return N }
