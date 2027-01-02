// Package unseenresultreject has calls of function values that go2lean does not see, in functions
// that use a //lean:heap node, in forms that the model does not have (issue #1566).
package unseenresultreject

//lean:heap
type Node struct {
	N int
	S []int
}

// Slice gets memory: it can be the slice of a node.
//
//lean:may_panic
//lean:ensures true
func Slice(n *Node, f func(*Node) []int) int {
	xs := f(n)
	n.S[0] = 1
	return xs[0]
}

// Arg gives memory that the function can keep and write.
//
//lean:may_panic
//lean:ensures true
func Arg(n *Node, f func([]int)) int {
	xs := []int{1}
	f(xs)
	n.N = xs[0]
	return n.N
}

type pair struct{ p *int }

//lean:may_panic
//lean:ensures true
func Struct(n *Node, f func() pair) int { q := f(); n.N = 1; return *q.p }

//lean:may_panic
//lean:ensures true
func Error(n *Node, f func() error) bool { e := f(); n.N = 1; return e == nil }

//lean:may_panic
//lean:ensures true
func Func(n *Node, f func() func() int) int { g := f(); n.N = 1; return g() }

//lean:may_panic
//lean:ensures true
func Defer(n *Node, f func(int)) { defer f(n.N) }

//lean:may_panic
//lean:ensures true
func Literal(n *Node, f func(int) int) int {
	g := func() int { return f(1) }
	n.N = g()
	return n.N
}

func run(f func() int) int { return f() }

// Helper gives it to a function with no state.
//
//lean:may_panic
//lean:ensures true
func Helper(n *Node, f func() int) int { n.N = run(f); return n.N }

// Order reads a field in the statement of the call.
//
//lean:may_panic
//lean:ensures true
func Order(n *Node, f func() int) int { return n.N + f() }

// Range changes the slice, or the function does.
//
//lean:may_panic
//lean:ensures true
func Range(n *Node, f func(int) int) int {
	r := 0
	for _, x := range n.S {
		r = f(x)
	}
	return r
}

// FuncArg gives a function, which the function can keep.
//
//lean:may_panic
//lean:ensures true
func FuncArg(n *Node, f func(func(int) int) int) int {
	n.N = f(func(x int) int { return x })
	return n.N
}

//lean:may_panic
//lean:ensures true
func Direct(n *Node, f func() int) int {
	n.N = func() int { return f() }()
	return n.N
}

// pick runs a function value only if its type argument is one.
//
//lean:may_panic
func pick[T any](n *Node, v T, g func(T) int) int {
	n.N = g(v)
	apply := func(x T, h func(T) int) int { return h(x) }
	return apply(v, func(x T) int {
		if f, ok := any(x).(func() int); ok {
			return f()
		}
		return 0
	})
}

//lean:may_panic
//lean:ensures true
func TypeArg(n *Node, f func() int, g func(func() int) int) int { return pick(n, f, g) }

func one[T any](n *Node, v T, g func(T) int) int {
	n.N = 1
	return g(v)
}

// two is fine: the types at its calls decide.
func two[T any](n *Node, v T, g func(T) int) int { return one(n, v, g) }

//lean:may_panic
//lean:ensures true
func TypeArgOfTwo(n *Node, f func() int) int {
	return two(n, f, func(f func() int) int { return 1 })
}
