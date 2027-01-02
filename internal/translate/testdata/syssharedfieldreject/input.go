package input

type Task struct{ Watch []string }
type Node struct{ Task Task }

func replace(other *Node) { other.Task.Watch = []string{"new"} }

//lean:system
func Alias() {
	node := &Node{Task: Task{Watch: []string{"a", "b"}}}
	for _, source := range node.Task.Watch {
		replace(node)
		_ = source
	}
}

//lean:system
func Concurrent() {
	node := &Node{Task: Task{Watch: []string{"a", "b"}}}
	go func(n *Node) { n.Task.Watch = nil }(node)
	for range node.Task.Watch {
	}
}

//lean:system
func Append() {
	node := &Node{Task: Task{Watch: []string{"a"}}}
	for range node.Task.Watch {
		node.Task.Watch = append(node.Task.Watch, "b")
	}
}
