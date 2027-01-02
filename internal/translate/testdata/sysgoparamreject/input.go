package sysgoparamreject

type graph struct {
	m map[string]int
	n int
}

type pair struct{ a, b int }

func use(g graph, done chan int) {
	go func() { done <- g.m["a"] }()
}

// A plain call: the caller can change the map after it.
//
//lean:system
func PlainCall() {
	g := graph{m: map[string]int{"a": 1}}
	done := make(chan int)
	use(g, done)
	g.m["a"] = 2
	<-done
}

func both(g graph, done chan int) {
	go func() { done <- g.m["a"] }()
}

//lean:system
func GoAndPlainCall() {
	g := graph{m: map[string]int{"a": 1}}
	done := make(chan int)
	go both(g, done)
	both(g, done)
	<-done
	<-done
}

func deferred(g graph, done chan int) {
	go func() { done <- g.m["a"] }()
}

//lean:system
func Deferred() {
	done := make(chan int, 1)
	defer deferred(graph{}, done)
}

func inner(g graph, done chan int) {
	go func() { done <- g.m["a"] }()
}

func outer(g graph, done chan int) {
	go inner(g, done)
}

// The caller of outer still has the map.
//
//lean:system
func Through() {
	g := graph{m: map[string]int{"a": 1}}
	done := make(chan int)
	outer(g, done)
	g.m["a"] = 2
	<-done
}

func started(g graph, done chan int) {
	go func() { done <- g.m["a"] }()
}

//lean:system
func CallerChanges() {
	g := graph{m: map[string]int{"a": 1}}
	done := make(chan int)
	go started(g, done)
	g.m["a"] = 2
	<-done
}

func changes(g graph, done chan int) {
	go func() { done <- g.m["a"] }()
	g.m["a"] = 2
}

func literalChanges(g graph, done chan int) {
	go func() { g.m["a"] = 2; done <- 1 }()
	_ = g.m["a"]
}

func deletes(g graph, done chan int) {
	go func() { delete(g.m, "a"); done <- 1 }()
}

func replaces(g graph, done chan int) {
	go func() { done <- g.n }()
	g = graph{}
}

func field(p pair, done chan int) {
	go func() { done <- p.a }()
	p.a = 2
}

func address(p pair, done chan int) {
	go func() { done <- p.a }()
	q := &p
	q.a = 2
}

//lean:system
func CalleeChanges() {
	done := make(chan int, 6)
	go changes(graph{m: map[string]int{"a": 1}}, done)
	go literalChanges(graph{m: map[string]int{"a": 1}}, done)
	go deletes(graph{m: map[string]int{"a": 1}}, done)
	go replaces(graph{}, done)
	go field(pair{}, done)
	go address(pair{}, done)
}

// The parameter of a literal.
//
//lean:system
func Literal() {
	done := make(chan int)
	go func(m map[string]int) {
		go func() { done <- m["a"] }()
	}(map[string]int{"a": 1})
	<-done
}

func slices(xs []int, done chan int) {
	go func() { done <- xs[0] }()
}

//lean:system
func SlicePlainCall() {
	xs := []int{1}
	done := make(chan int)
	slices(xs, done)
	xs[0] = 2
	<-done
}

// The parameter of a named literal, and a plain call of a function with a named
// literal that uses the parameter.
//
//lean:system
func Named() {
	m := map[string]int{"a": 1}
	set := func(m map[string]int) { m["a"] = 2 }
	set(m)
	namedUse(m)
}

func namedUse(m map[string]int) {
	get := func() { _ = m["a"] }
	get()
}

func namedChange(m map[string]int, done chan int) {
	set := func() { m["a"] = 2 }
	set()
	done <- 1
}

//lean:system
func NamedCalleeChanges() {
	done := make(chan int)
	go namedChange(map[string]int{"a": 1}, done)
	<-done
}
