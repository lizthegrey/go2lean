package graph

import "testing"

func TestGraph(t *testing.T) {
	g := New()
	m := &Node{Val: 1, owner: g}
	g.root.Add('a', m)
	g.root.Add('b', m)
	m.Add('c', g.root)
	if len(g.root.edges) != 2 || !g.root.last(m) || !m.last(g.root) {
		t.Error("an edge goes to another node")
	}
	if v := SetVal(g.root.edges[1].To, g.root.edges[0].To, 5); v != 5 || m.Val != 5 {
		t.Errorf("SetVal = %d, m.Val = %d, want 5", v, m.Val)
	}
	if g.n != 1 || g.root.owner != g {
		t.Error("the root is not the one of New")
	}
}
