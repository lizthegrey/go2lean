package sharedentry

type graph struct {
	Parents map[string][]string
}

//lean:system
func ParentsOK() {
	d := &graph{Parents: map[string][]string{"task": {"a", "b"}, "other": {"x"}}}
	k := "task"
	n := 0
	for _, parent := range d.Parents[k] {
		if n == 0 && parent != "a" || n == 1 && parent != "b" {
			panic(1)
		}
		k = "other"
		n++
	}
	if n != 2 {
		panic(2)
	}
	for range d.Parents["missing"] {
		panic(3)
	}
}

//lean:system
func UpdateOK() {
	d := &graph{Parents: map[string][]string{"t": {"a", "b"}}}
	start, done := make(chan int), make(chan int)
	go func(g *graph) {
		<-start
		g.Parents["t"][1] = "c"
		done <- 1
	}(d)
	for i, parent := range d.Parents["t"] {
		if i == 0 {
			start <- 1
			<-done
			continue
		}
		if parent != "c" {
			panic(1)
		}
	}
}

// The first read and the first iteration happen before the write.
// Only a read of the second element can race.
//
//lean:system
func SecondRace() {
	d := &graph{Parents: map[string][]string{"t": {"a", "b"}}}
	start, done := make(chan int), make(chan int)
	go func(g *graph) {
		<-start
		g.Parents["t"][1] = "c"
		done <- 1
	}(d)
	for i, parent := range d.Parents["t"] {
		if i == 0 {
			start <- 1
		}
		if parent == "" {
			panic(1)
		}
	}
	<-done
}

// An index alone does not read the element after the send.
//
//lean:system
func IndexOK() {
	d := &graph{Parents: map[string][]string{"t": {"a", "b"}}}
	start, done := make(chan int), make(chan int)
	go func(g *graph) {
		<-start
		g.Parents["t"][1] = "c"
		done <- 1
	}(d)
	for i := range d.Parents["t"] {
		if i == 0 {
			start <- 1
		}
	}
	<-done
}

type node struct{ Name string }
type dag struct{ Children map[string][]string }

// The key is read once, but the second child is read after the writes.
//
//lean:system
func ChildrenOK() {
	d := &dag{Children: map[string][]string{"a": {"b", "c"}, "other": {"x", "y"}}}
	n := &node{Name: "a"}
	alias := n
	count := 0
	for _, child := range d.Children[n.Name] {
		if count == 0 {
			if child != "b" {
				panic(1)
			}
			alias.Name = "other"
			d.Children["a"][1] = "new"
		} else if child != "new" {
			panic(2)
		}
		count++
	}
	if count != 2 {
		panic(3)
	}
}

// Only the second element read can race.
//
//lean:system
func ChildRace() {
	d := &dag{Children: map[string][]string{"a": {"b", "c"}}}
	n := &node{Name: "a"}
	start, done := make(chan int), make(chan int)
	go func() {
		<-start
		d.Children["a"][1] = "new"
		done <- 1
	}()
	for i, child := range d.Children[n.Name] {
		if i == 0 {
			start <- 1
		}
		if child == "" {
			panic(1)
		}
	}
	<-done
}

// A missing entry still reads the field used as the key.
//
//lean:system
func KeyRace() {
	d := &dag{Children: map[string][]string{}}
	n := &node{Name: "a"}
	done := make(chan int)
	go func() { n.Name = "b"; done <- 1 }()
	for range d.Children[n.Name] {
		panic(1)
	}
	<-done
}

//lean:system
func NilKeyPanic() {
	d := &dag{Children: map[string][]string{}}
	nodes := map[string]*node{}
	n := nodes["missing"]
	for range d.Children[n.Name] {
	}
}
