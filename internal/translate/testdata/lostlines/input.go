// Package lostlines has contracts with a part that go2lean does not read (issue #1315): with
// lean:requires in the text of the package, there is no error.
package lostlines

// Space has a space after the slashes.
//
// lean:requires 0 <= i && i < len(b)
//
//lean:trusted
func Space(b []byte, i int) byte { return b[i] }

// Lean:requires 0 <= i
// lean requires i < len(b)
//
//lean:trusted
func Typos(b []byte, i int) byte { return b[i] }

/*
lean.requires 0 <= i && i < len(b)
*/
//lean:trusted
func Block(b []byte, i int) byte { return b[i] }

// Next has the second line of its condition here, where gofmt puts it.
// && i < len(b)
//
//lean:requires 0 <= i
//lean:trusted
func Next(b []byte, i int) byte { return b[i] }

//lean:requires 0 <= i // && i < len(b)
//lean:ensures result == 0 /* || result == 1 */
//lean:trusted
func Comment(b []byte, i int) byte { return b[i] }

//lean:ensures result >= 0
func Loop(n int) int {
	s := 0
	//lean:invariant s >= 0
	// || s == n
	// lean:decreases n - i
	for i := 0; i < n; i++ {
		s = 1
	}
	return s
}

//lean:system
//lean:always n >= 0 // && n < 1
func System() {
	n := 0
	n++
	_ = n
}

// lean:heap
type node struct{ n int }

// Left is not in the model, and its line is an error too.
//
// lean:may_panic
func Left(c chan int) {
	select {
	case <-c:
	}
}

// Implies has a second line that starts with an arrow.
//
// ==> b[j] == 0
//
//lean:trusted
//lean:ensures forall j int :: 0 <= j && j < i
func Implies(b []byte, i int) byte { return b[i] }

//lean:requires i >= 0
//lean:on_panic i >= len(b) // && len(b) > 0
func Panics(b []byte, i int) byte { return b[i] }

// each calls f, and a copy of it has the same lost line.
//
// && n < 10
//
//lean:requires 0 <= n
func each(n int, f func(int)) {
	//lean:invariant 0 <= i
	for i := 0; i < n; i++ {
		f(i)
	}
}

//lean:ensures true
func Callee(n int) int {
	s := 0
	//lean:callee requires n >= 0 // && n < 10
	//lean:callee ensures true
	each(n, func(i int) { s = i })
	return s
}

//lean:ensures true
func Again(n int) int {
	s := 0
	//lean:callee ensures true
	each(n, func(i int) { s = i })
	return s
}

//lean:ensures true
func CalleeNext(n int) int {
	s := 0
	//lean:callee ensures true
	// && n < 10
	each(n, func(i int) { s = i })
	return s
}
