// Package use uses instances of the generic types of package named.
package use

import "example.com/depgenericnamed/named"

type Conf struct {
	Widths named.Mapper[int, int]
	Names  named.List[string]
}

//lean:ensures true
func Get(c Conf, k int) int { return c.Widths.Get(k) + len(c.Names) }

//lean:ensures true
func Set(k, v int) int {
	m := named.NewMapper[int, int]()
	m.Set(k, v)
	return m.Get(k)
}

//lean:ensures true
func Put(l named.List[int], i, x int) { l.Put(i, x) }

//lean:ensures true
func Conv(m map[string]int, k string) int { return named.Mapper[string, int](m).Get(k) }
