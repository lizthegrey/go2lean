// Package typemid has a struct that holds one of package typefar.
package typemid

import "example.com/multipkg/typefar"

type M struct {
	P typefar.P
	N int
}

func Get(n int) M { return M{typefar.P{X: n, Y: 1}, n} }
