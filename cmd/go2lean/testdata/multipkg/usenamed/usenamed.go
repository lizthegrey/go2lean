// Package usenamed uses instances of the generic named types of package named.
package usenamed

import "example.com/multipkg/named"

// Conf has two instances.
type Conf struct {
	Widths named.Mapper[int, int]
	Names  named.List[string]
}

// Width reads a map of another package's type.
//
//lean:ensures true
func Width(c Conf, k int) int { return c.Widths.Get(k) + len(c.Names) }

// First writes the first element, through a method.
//
//lean:requires len(l) > 0
//lean:ensures len(l) == old(len(l))
func First(l named.List[int], x int) { l.Put(0, x) }

// Two is a conversion from a type that is not generic.
//
//lean:ensures true
func Two(m map[string]int) bool { return named.Mapper[string, int](m).Two(1) }
