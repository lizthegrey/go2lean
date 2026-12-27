// Package targetread has an index in a target that reads what the call on the right
// side writes (issue #1204). The Go compiler evaluates a builtin function and an
// assertion before the call, and a place and arithmetic after it.
package targetread

type pt struct{ a, b int }

type S struct {
	n int
	w []int
	s string
	q pt
	z [9]int
}

func set(w []int) int { w[0] = 2; return 5 }

func set2(w []int) (result int, ok bool) { w[0] = 2; return 5, true }

func (s *S) next() int { s.n = 2; s.w = make([]int, 3); s.s = "bb"; s.q.a = 2; return 5 }

func which(z []int) int {
	for i, v := range z {
		if v != 0 {
			return i
		}
	}
	return -1
}

func Plain() int  { z, w := make([]int, 9), []int{1}; z[w[0]] = set(w); return which(z) }
func Add() int    { z, w := make([]int, 9), []int{1}; z[w[0]+1] = set(w); return which(z) }
func Min() int    { z, w := make([]int, 9), []int{1}; z[min(w[0], 7)] = set(w); return which(z) }
func Max() int    { z, w := make([]int, 9), []int{1}; z[max(w[0], 0)] = set(w); return which(z) }
func Mix() int    { z, w := make([]int, 90), []int{1}; z[min(w[0], 7)*10+w[0]] = set(w); return which(z) }
func Mix2() int   { z, w := make([]int, 90), []int{1}; z[w[0]+min(w[0], 7)*10] = set(w); return which(z) }
func Assert() int { z, w := make([]int, 9), []int{1}; z[any(w[0]).(int)] = set(w); return which(z) }
func Two() int    { z, w := make([]int, 9), []int{1}; z[min(w[0], 7)], _ = set2(w); return which(z) }
func Two2() (int, bool) {
	z, w := make([]int, 90), []int{1}
	ok := false
	z[w[0]+min(w[0], 7)*10], ok = set2(w)
	return which(z), ok
}
func Inner() int {
	x, z, w := []int{0, 1, 2, 3}, make([]int, 9), []int{1}
	z[x[min(w[0], 3)]] = set(w)
	return which(z)
}
func Outer() int {
	x, z, w := []int{0, 1, 2, 3}, make([]int, 9), []int{1}
	z[min(x[w[0]], 3)] = set(w)
	return which(z)
}
func Row() int {
	z, w := [][]int{{0, 0, 0}, {0, 0, 0}, {0, 0, 0}}, []int{1}
	z[min(w[0], 2)][w[0]] = set(w)
	return which(z[0])*100 + which(z[1])*10 + which(z[2])
}
func Row2() int {
	z, w := [][]int{{0, 0, 0}, {0, 0, 0}, {0, 0, 0}}, []int{1}
	z[w[0]][min(w[0], 2)] = set(w)
	return which(z[0])*100 + which(z[1])*10 + which(z[2])
}
func Len() int { z, s := make([]int, 9), S{w: []int{1, 1}}; z[len(s.w)-1] = s.next(); return which(z) }
func LenP() int {
	z, s := make([]int, 9), &S{w: []int{1, 1}}
	z[len(s.w)-1] = s.next()
	return which(z)
}
func Field() int { z, s := make([]int, 9), S{n: 1}; z[s.n] = s.next(); return which(z) }
func StrP() int  { m, s := map[string]int{}, S{s: "a"}; m[s.s] = s.next(); return m["a"]*10 + m["bb"] }
func Self() int  { s := S{n: 1}; s.z[min(s.n, 7)] = s.next(); return which(s.z[:]) }
func Conv() int  { z, w := make([]int, 9), []int{1}; z[uint8(w[0])] = set(w); return which(z) }
func MapI() int  { m, w := map[int]int{}, []int{1}; m[w[0]+1] = set(w); return m[2]*10 + m[3] }
func Pure() int {
	m, s, w := map[pt]int{}, S{n: 1}, []int{1}
	m[pt{s.n, 0}] = set(w)
	return m[pt{1, 0}]
}
func InMin(w []int, k int) int { z := make([]int, 9); z[min(w[0], k&7)] = set(w); return which(z) }
func InMix(w []int) int {
	z := make([]int, 90)
	z[max(min(w[0], 7), 0)*10+w[0]] = set(w)
	return which(z)
}
func InOp(w []int) int { z := make([]int, 9); z[len(w)&7] += len(w); return which(z) }
func Inner2() int {
	m, z, w := map[int]int{1: 1, 2: 2}, make([]int, 9), []int{1}
	z[m[w[0]]] = set(w)
	return which(z)
}
func Inner3() (int, bool) {
	m, z, w, ok := map[int]int{1: 1, 2: 2}, make([]int, 9), []int{1}, false
	z[m[w[0]]], ok = set2(w)
	return which(z), ok
}
func Lit() int {
	m, k := map[int]int{}, 1
	f := func() int { k = 2; return 5 }
	m[k] = f()
	return m[1]*10 + m[2]
}
func LitMin() int {
	z, k := make([]int, 9), 1
	f := func() int { k = 2; return 5 }
	z[min(k, 7)] = f()
	return which(z)
}
