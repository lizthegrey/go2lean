package closurearg

import "strings"

// Issue #1750: a literal that changes a variable around it can be an argument
// of a function that only calls it. The model has a copy of the function for
// the literal.

type List struct {
	Keys []int
	N    int
}

// Each calls f on each key.
func Each(xs []int, f func(int)) {
	for _, x := range xs {
		f(x)
	}
}

// Until stops if f says so. It calls itself with f.
//
//lean:requires l != nil && 0 <= i
//lean:decreases len(l.Keys) - i
func (l *List) Until(i int, f func(k int) bool) bool {
	if i >= len(l.Keys) {
		return false
	}
	stop := f(l.Keys[i])
	if stop {
		return true
	}
	stop = l.Until(i+1, f)
	return stop
}

// Both gives f to two functions.
//
//lean:requires l != nil
func (l *List) Both(f func(int) bool) {
	l.Until(0, f)
	Loop(l.N, f)
}

//lean:ensures true
func Sum(xs []int) int {
	n := 0
	Each(xs, func(x int) { n += x })
	return n
}

// The function has a variable x, and the literal changes another one.
//
//lean:ensures true
func Names(xs []int) []int {
	var x []int
	Each(xs, func(k int) { x = append(x, k) })
	return x
}

//lean:requires l != nil
func (l *List) Copy() []int {
	var out []int
	l.Until(0, func(k int) bool {
		out = append(out, k)
		return false
	})
	return out
}

//lean:requires l.N <= 100
func Count(l List) int {
	n := 0
	l.Both(func(int) bool { n++; return n < 9 })
	return n
}

// Scale has a contract: //lean: lines before the statement are those of the
// literal, and the copy has the lines of Loop that do not name f.
//
//lean:requires 0 <= n && n <= 100
//lean:ensures true
func Scale(n int) int {
	last := 0
	//lean:ensures last == i && result
	Loop(n, func(i int) bool { last = i; return true })
	return last
}

// Two calls of one function in a function: each has a copy with its lines.
//
//lean:requires n <= 50
func Twice(n int) int {
	total := 0
	//lean:ensures result
	Loop(n, func(i int) bool { total += i; return true })
	//lean:ensures !result
	Loop(n+1, func(i int) bool { total -= i; return false })
	return total
}

// Loop calls f on the numbers less than n.
//
//lean:requires forall i int :: returns(f(i))
//lean:requires n <= 100
//lean:ensures true
func Loop(n int, f func(int) bool) {
	//lean:invariant 0 <= i
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		f(i)
	}
}

// Add calls f on each element, with an index that the caller also uses.
func Add(xs []int, f func(i, x int)) {
	//lean:decreases len(xs) - i
	for i := 0; i < len(xs); i++ {
		f(i, xs[i])
	}
}

// Lines of the caller about the copy of the function (callee) and about the
// literal. The loop has a line of its own, and a name of the function with the
// name of a variable that the literal or its contract uses is iIn in the copy.
//
//lean:ensures result <= len(xs)
func Callee(xs []int) int {
	i := 0
	//lean:callee requires i == 0 && len(xsIn) == len(xs)
	//lean:callee ensures i <= len(xs)
	//lean:callee invariant 0 <= iIn && i <= iIn && iIn <= len(xs)
	//lean:requires i < len(xs)
	//lean:ensures i <= old(i) + 1
	Add(xs, func(_, x int) {
		if x > 0 {
			i++
		}
	})
	return i
}

func words(xs []string, f func(string) bool) {
	for _, x := range xs {
		if !f(x) {
			return
		}
	}
}

// Join writes a strings.Builder and a counter in the literal, as gjson's
// modifiers do.
//
//lean:ensures true
func Join(xs []string) string {
	var out strings.Builder
	n := 0
	words(xs, func(x string) bool {
		if n > 0 {
			out.WriteByte(',')
		}
		out.WriteString(x)
		n++
		return n < 100
	})
	return out.String()
}

// The literal calls the Error method of error, which is in no package (#1804).
func CountNo(xs []int, err error) int {
	n := 0
	Each(xs, func(x int) {
		if err != nil && err.Error() == "no" {
			n += x
		}
	})
	return n
}
