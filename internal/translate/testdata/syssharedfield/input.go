package watch

type Strings []string
type Task struct {
	Watch Strings `json:"watch,omitempty"`
}
type TaskNode struct {
	Name string `json:"name"`
	Task Task   `json:"task"`
}

//lean:system
func WatchOK() {
	node := &TaskNode{Task: Task{Watch: Strings{"one", "two"}}}
	count := 0
	for _, source := range node.Task.Watch {
		if count == 0 {
			node.Task.Watch[1] = "next"
			node = &TaskNode{Task: Task{Watch: Strings{"new"}}}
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
