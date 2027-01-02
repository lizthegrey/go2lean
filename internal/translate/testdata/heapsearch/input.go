// Package heapsearch has function literals of sort.Search that read the heap
// (issue #90).
package heapsearch

import "sort"

//lean:heap
type node struct {
	n  int
	ks []int
}

// find reads the node in the literal.
//
//lean:requires p != nil
//lean:ensures 0 <= result && result <= len(p.ks)
func find(p *node, k int) int {
	i := sort.Search(len(p.ks), func(i int) bool { return p.ks[i] >= k })
	return i
}

// later writes the node and the variables of the literal after the call.
//
//lean:requires p != nil
//lean:ensures p.n == 0
func later(p *node, k int) int {
	i := sort.Search(9, func(i int) bool { return i >= p.n+k })
	p.n = 0
	k = i
	return k
}
