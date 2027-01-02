package harnessnames

// The harness writes these names in the namespace of the package (issue #868).

type IO struct{ N int }

type GoShow struct{ N int }

func goShow(n int) int { return n + 1 }

func showResult(n int) int { return n + 2 }

func toString(n int) int { return n + 3 }

func main() {}

func Both(x IO, y GoShow) (GoShow, IO) {
	return GoShow{goShow(x.N)}, IO{showResult(toString(y.N))}
}

// assert and erased start an element of a do block of Lean (issue #1529).

func assert(n int) bool { return n == 1 }

func erased(n int) int { return n }

func Words(n int) bool { return assert(n) || assert(erased(n)) }

var _ = 0
