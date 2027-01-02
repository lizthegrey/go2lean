package watch

type Strings []string
type Task struct{ Watch Strings }
type TaskNode struct {
	Name string
	Task Task
}

//lean:system
func WatchOK() {
	node := &TaskNode{Task: Task{Watch: Strings{"one", "two"}}}
	count := 0
	for _, source := range node.Task.Watch {
		if count == 0 {
			node.Task.Watch[1] = "next"
		}
		if count == 1 && source != "next" {
			panic(1)
		}
		count++
	}
	if count != 2 {
		panic(2)
	}
}

// Only the second value read can race with the write.
//
//lean:system
func SecondRace() {
	node := &TaskNode{Task: Task{Watch: Strings{"one", "two"}}}
	start, done := make(chan int), make(chan int)
	go func(n *TaskNode) {
		<-start
		n.Task.Watch[1] = "next"
		done <- 1
	}(node)
	for i, source := range node.Task.Watch {
		if i == 0 {
			start <- 1
		}
		if source == "" {
			panic(1)
		}
	}
	<-done
}

//lean:system
func IndexOK() {
	node := &TaskNode{Task: Task{Watch: Strings{"one", "two"}}}
	start, done := make(chan int), make(chan int)
	go func(n *TaskNode) {
		<-start
		n.Task.Watch[1] = "next"
		done <- 1
	}(node)
	for i := range node.Task.Watch {
		if i == 0 {
			start <- 1
		}
	}
	<-done
}

//lean:system
func MissingPanic() {
	nodes := map[string]*TaskNode{}
	node := nodes["missing"]
	for range node.Task.Watch {
	}
}
