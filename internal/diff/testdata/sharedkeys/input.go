package sharedkeys

type node struct{ n int }
type graph struct {
	Name    string
	Nodes   map[string]*node
	Parents map[string][]string
}

//lean:system
func RootsOK() {
	subgraph := &graph{Nodes: map[string]*node{"a": {n: 1}, "b": {n: 2}}, Parents: map[string][]string{"b": {"a"}}}
	events := make(chan string, 2)
	for taskName := range subgraph.Nodes {
		if len(subgraph.Parents[taskName]) == 0 {
			events <- taskName
		}
	}
	close(events)
	first := <-events
	_, more := <-events
	if first != "a" || more {
		panic(1)
	}
}

//lean:system
func RebindOK() {
	g := &graph{Nodes: map[string]*node{"a": {}, "b": {}}}
	count := 0
	for range g.Nodes {
		g = &graph{}
		count++
	}
	if count != 2 {
		panic(1)
	}
	for range g.Nodes {
		panic(2)
	}
}

//lean:system
func NilPanic() {
	graphs := map[string]*graph{}
	g := graphs["missing"]
	for range g.Nodes {
	}
}

//lean:system
func NodeRace() {
	p := &node{}
	g := &graph{Nodes: map[string]*node{"a": p}}
	done := make(chan int)
	go func() { p.n = 1; done <- 1 }()
	for k := range g.Nodes {
		_ = g.Nodes[k].n
	}
	<-done
}
