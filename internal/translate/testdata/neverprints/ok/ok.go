// Package ok gives such a value to code that cannot print it.
package ok

import (
	"example.com/neverprints/chain"
	"example.com/neverprints/lib"
)

var N int

type Bad int

func (b Bad) String() string { N++; return "bad" }

func Size() int { return lib.Size(Bad(1)) + N }

func Chain() int { return chain.Size(Bad(1)) + N }

func List() int {
	l := &lib.L{}
	l.Add(Bad(1))
	return l.Size() + N
}

func Id() bool { _, ok := lib.Id(Bad(1)).(Bad); return ok }

func Mk() int { return int(lib.Mk(Bad(1)).V) }

func Hold() bool { return lib.Hold(Bad(1)).X == nil }
