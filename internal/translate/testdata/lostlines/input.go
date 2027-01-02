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
