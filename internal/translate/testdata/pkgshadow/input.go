// Package pkgshadow has variables of the model, and of inner blocks, with the
// name of a package variable: they must not hide it (issue #1202).
package pkgshadow

var v = 100
var ret = 7
var done = 8
var i = 9
var ok = true

const k = 5

type T struct{ k, v int }

func F(t *T) int { t.k++; return v }

func Block(a int) int {
	{
		v := a
		_ = v
	}
	return v
}

func Branch(a int) int {
	if a > 0 {
		k := a
		_ = k
	}
	return k
}

func Ret(xs []int) int {
	for _, x := range xs {
		if x > 0 {
			return x + ret + done + i
		}
	}
	return ret + done + i
}

func Loop(n int) int {
	s := 0
	for j := range 3 {
		if j == n {
			break
		}
		s += done + i + v
	}
	return s
}

func Comma(m map[int]int) int {
	x, found := m[1]
	if found && ok {
		return x
	}
	return 0
}

func Inc(a []int) int {
	a[0] += v
	a[0]++
	return v
}

func Run() int {
	t := &T{}
	a := F(t)
	b := Block(1)
	c := Branch(1)
	d := Ret(nil)
	e := Loop(5)
	s := []int{1}
	g := Inc(s)
	return a*1000000 + b*1000 + c*100 + d + e + g
}

var s0 = 40
var s1 = 41
var retv = 6

type N struct {
	a []T
	k int
}

func Lambda(n *N) int {
	n.a[0].k = s0 + s1
	n.k = s0
	return n.k
}

func RunLambda() int {
	n := &N{a: []T{{}}}
	r := Lambda(n)
	return r*1000 + n.a[0].k
}

func Early(n int) int {
	for i := range 3 {
		if i == n {
			return retv
		}
	}
	return retv
}

func Lit() int {
	g := func(a int) int {
		v := a
		_ = v
		return 0
	}
	_ = g(1)
	return v
}
