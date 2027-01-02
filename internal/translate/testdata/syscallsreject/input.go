package syscallsreject

// Each construct here is an error in a concurrent program.
//
//lean:system
func Run() {
	down(3)
	defer add(1, 2)
	total(1, 2)
}

// down calls itself.
func down(n int) {
	if n > 0 {
		down(n - 1)
	}
}

func add(x, y int) int { return x + y }

func total(xs ...int) {}
