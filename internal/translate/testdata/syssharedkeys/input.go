package input

type node struct{ n int }
type graph struct{ nodes map[int]*node }

//lean:system
func Keys() {
	g := &graph{nodes: map[int]*node{1: {}, 2: {}}}
	for k := range g.nodes {
		if k == 2 {
			panic(1)
		}
		break
	}
}
