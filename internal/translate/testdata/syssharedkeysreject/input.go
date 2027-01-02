package input

type node struct{ n int }
type graph struct{ nodes map[int]*node }

func remove(other *graph) { delete(other.nodes, 1) }

//lean:system
func DeleteAlias() {
	g := &graph{nodes: map[int]*node{1: {}, 2: {}}}
	for range g.nodes {
		remove(g)
	}
}

//lean:system
func Insert() {
	g := &graph{nodes: map[int]*node{1: {}}}
	go func(other *graph) { other.nodes[2] = &node{} }(g)
	for k := range g.nodes {
		_ = k
	}
}

//lean:system
func Replace() {
	g := &graph{nodes: map[int]*node{1: {}}}
	for range g.nodes {
		g.nodes = map[int]*node{}
	}
}

//lean:system
func Values() {
	g := &graph{nodes: map[int]*node{1: {}}}
	for _, v := range g.nodes {
		_ = v.n
	}
}
