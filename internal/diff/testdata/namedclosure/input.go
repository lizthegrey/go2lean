package namedclosure

type graph struct{ Children map[string][]string }
type task struct {
	Name string
	Gen  int
}

//lean:system
func QueueOK() {
	d := &graph{Children: map[string][]string{"a": {"b", "c"}}}
	node := &task{Name: "a"}
	events := make(chan string, 2)
	done := make(chan int)
	go func() {
		queueChildren := func() {
			node.Gen++
			for _, child := range d.Children[node.Name] {
				events <- child
			}
		}
		queueChildren()
		done <- 1
	}()
	<-done
	first := <-events
	second := <-events
	if first != "b" || second != "c" || node.Gen != 1 {
		panic(1)
	}
}

//lean:system
func RepeatOK() {
	x := 0
	f := func() {
		if x == 0 {
			return
		}
		x++
	}
	f()
	x = 4
	f()
	{
		f := func() { x += 2 }
		f()
	}
	(f)()
	if x != 8 {
		panic(1)
	}
}

//lean:system
func CapturedRace() {
	x := 0
	bump := func() { x++ }
	done := make(chan int)
	go func() { x = 1; done <- 1 }()
	bump()
	<-done
}

//lean:system
func ChildRace() {
	d := &graph{Children: map[string][]string{"a": {"b", "c"}}}
	node := &task{Name: "a"}
	start, done := make(chan int), make(chan int)
	queueChildren := func() {
		for i, child := range d.Children[node.Name] {
			if i == 0 {
				start <- 1
			}
			if child == "" {
				panic(1)
			}
		}
	}
	go func() { <-start; d.Children["a"][1] = "x"; done <- 1 }()
	queueChildren()
	<-done
}

//lean:system
func ReadPanic() {
	x := 0
	check := func() {
		if x == 1 {
			panic(1)
		}
	}
	x = 1
	check()
}
