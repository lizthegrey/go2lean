// Package mayblock has functions with //lean:may_block (issue #1140): a loop
// with no measure has an unknown bound, and the contract permits the stop at it.
package mayblock

//lean:may_block
//lean:ensures result == 0
func Down(n int) int {
	for n != 0 {
		n -= 2
	}
	return n
}

// Forever never returns.
//
//lean:may_block no measure
//lean:ensures false
func Forever() {
	for {
	}
}

// Mixed has a loop with a measure in one with none, and a condition that the
// model checks in the body.
//
//lean:may_block
//lean:requires d != 0
func Mixed(n, d int) int {
	sum := 0
	for i := n; i/d != 3; i++ {
		//lean:invariant 0 <= j && j <= 4
		//lean:decreases 4 - j
		for j := 0; j < 4; j++ {
			sum += j
		}
	}
	return sum
}

// Twice has two loops with no measure, one in the other.
//
//lean:may_block
func Twice(n int) int {
	for n != 1 {
		for n%2 == 0 {
			n /= 2
		}
		n = 3*n + 1
	}
	return n
}

// Calls calls functions with the directive, and has a loop of its own.
//
//lean:may_block
//lean:ensures result >= 0
func Calls(n int) int {
	total := 0
	//lean:invariant 0 <= i && i <= 3 && total == 0
	//lean:decreases 3 - i
	for i := 0; i < 3; i++ {
		total += Down(n + i)
	}
	if Down(n) == 0 && total == 0 {
		return total
	}
	return 0
}

// Both permits a panic too.
//
//lean:may_block
//lean:may_panic
//lean:ensures result == 0
func Both(xs []int) int { return Down(xs[0]) }

// Recv waits for something that go2lean does not model.
//
//lean:trusted
//lean:may_block
//lean:ensures result > 0
func Recv(n int) int {
	c := make(chan int)
	go func() { c <- n }()
	return Down(<-c) + 1
}

type point struct{ x, y int }

//lean:may_block
//lean:ensures result == 0
func (p point) down() int { return Down(p.x) }

// Method calls a method of a value.
//
//lean:may_block
//lean:ensures result == 0
func Method(x int) int {
	p := point{x: x}
	return p.down()
}

//lean:may_block
func Until[T comparable](xs []T, want T) int {
	if len(xs) == 0 {
		return 0
	}
	i := 0
	//lean:invariant 0 <= i && i < len(xs)
	for xs[i] != want {
		i = (i + 1) % len(xs)
	}
	return i
}

//lean:may_block
func UseUntil() int { return Until([]int{1, 2}, 2) }

//lean:heap
type node struct {
	n    int
	next *node
}

// Last does not return for a ring.
//
//lean:may_block
//lean:requires p != nil
//lean:ensures result != nil
func Last(p *node) *node {
	//lean:invariant p != nil
	for p.next != nil {
		p = p.next
	}
	return p
}

var count int

// Spin changes the state of the package.
//
//lean:may_block
func Spin(n int) {
	for count != n {
		count += 2
	}
}

// The names of the library that the loop uses: the constant must not hide the
// bound of the model, which no proof knows.
const loopBound = 0

func loopTurn(turns int) int { return turns }

//lean:may_block
//lean:ensures result == 0
func Names(turns int) int {
	for turns != loopBound {
		turns = loopTurn(turns) - 1
	}
	return turns
}

type cell struct {
	n   int
	arr [3]int
}

func (c *cell) set(n int) { c.n = n }

//lean:may_block
//lean:requires c != nil
func sizes(c *cell) int { return len(c.arr) + Down(1) }

func plus(a, b int) int { return a + b }

// Order has the statements in which only one order is possible: one operation
// needs the result of the other, or they are the sides of && or ||. The others
// cannot panic.
//
//lean:may_block
//lean:requires 0 <= i && i < len(xs) && len(xs) == len(ys)
//lean:ensures true
func Order(xs, ys []int, i int, u uint, arr [3]int, m map[int]int, x, y float64) int {
	c := cell{}
	z := x/y + float64(Down(i))
	if z > x {
		return m[i] + Down(i) + len(c.arr)
	}
	a := Down(xs[i])
	a = xs[min(max(Down(a), 0), len(xs)-1)]
	a = Down(Down(a)) + len(xs) + 1<<u + a/2 + arr[1]
	a, b := Down(a), a
	c.n = Down(b)
	arr[2] = Down(a)
	if i < len(xs) && xs[i] > 0 && Down(i) == 0 && ys[i] > 0 || xs[i] == 1 {
		return plus(Down(a), 1)
	}
	switch Down(a) {
	case 1, 2:
		return c.n
	}
	return a
}

// With may_panic the contract permits the panic too.
//
//lean:may_block
//lean:may_panic
//lean:ensures true
func OrderPanic(xs []int, i int) int { return xs[i] + Down(i) }

// The body of a trusted function has no model.
//
//lean:may_block
//lean:trusted the body is not looked at
//lean:ensures true
func OrderTrusted(xs []int, i int) int { return xs[i] + Down(i) }

// The method gets the pointer, so nothing reads through it before the call.
//
//lean:may_block
//lean:requires c != nil
//lean:ensures true
func OrderMethod(c *cell, a int) { c.set(Down(a)) }
