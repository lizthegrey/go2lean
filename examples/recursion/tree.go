package recursion

// Branch is a node of a search tree. Height is the measure of a recursion down the tree.
//
//lean:heap
type Branch struct {
	Val, Height int
	L, R        *Branch
}

// isTree tells that p is nil or the root of a tree: there is a set of nodes with p in it, each
// with a height, and with children that are in the set and lower. So a recursion down the tree
// ends. A cycle has no such heights.
//
//lean:def ∃ S : Ref Branch → Prop, (∀ r, p = some r → S r) ∧
//lean:def   ∀ r, S r → 0 < (h.heapBranch.read r).Height.toInt ∧
//lean:def     ∀ c, (h.heapBranch.read r).L = some c ∨ (h.heapBranch.read r).R = some c →
//lean:def       S c ∧ (h.heapBranch.read c).Height.toInt < (h.heapBranch.read r).Height.toInt
func (p *Branch) isTree() bool { return true }

// Find looks for v. The default frame of the contract says that it writes no node.
//
//lean:requires p.isTree()
//lean:ensures ok == (result != nil)
//lean:ensures ok ==> result.Val == v
//lean:decreases p.Height
func (p *Branch) Find(v int) (result *Branch, ok bool) {
	if p == nil {
		return nil, false
	}
	if p.Val == v {
		return p, true
	}
	if v < p.Val {
		return p.L.Find(v)
	}
	return p.R.Find(v)
}

// FindNew makes a tree with one child, and looks for v. Its proof has to show isTree.
//
//lean:ensures true
func FindNew(a, b, v int) bool {
	l := &Branch{Val: b, Height: 1}
	p := &Branch{Val: a, Height: 2, L: l}
	_, ok := p.Find(v)
	return ok
}

// Insert adds v below p, at most d levels down.
//
//lean:requires 0 <= d
//lean:ensures result != nil
//lean:ensures p != nil ==> result == p
//lean:decreases d
func Insert(p *Branch, v, d int) *Branch {
	if p == nil {
		return &Branch{Val: v, Height: 1}
	}
	if d == 0 {
		return p
	}
	if v < p.Val {
		p.L = Insert(p.L, v, d-1)
	} else {
		p.R = Insert(p.R, v, d-1)
	}
	return p
}

// calls counts the calls of Ping and Pong.
var calls int

// Ping and Pong call each other and change a package variable.
//
//lean:requires 0 <= n && 0 <= calls && calls + n < 1000000
//lean:ensures calls == old(calls) + n + 1
//lean:decreases n
func Ping(n int) bool {
	calls++
	if n == 0 {
		return true
	}
	return Pong(n - 1)
}

// Pong is the other half of Ping.
//
//lean:requires 0 <= n && 0 <= calls && calls + n < 1000000
//lean:ensures calls == old(calls) + n + 1
//lean:decreases n
func Pong(n int) bool {
	calls++
	if n == 0 {
		return false
	}
	return Ping(n - 1)
}
