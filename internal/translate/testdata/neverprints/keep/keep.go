// Package keep keeps a value that it gets, and prints it in another call or later.
package keep

import "fmt"

var last any

//lean:trusted
func Put(x any) { last = x }

//lean:trusted
func Show() string { return fmt.Sprint(last) }

type Box struct{ x any }

var box = &Box{}

//lean:trusted
func Set(x any) { box.x = x }

func fill(b *Box, x any) { b.x = x }

//lean:trusted
func SetIn(x any) { fill(box, x) }

var ch = make(chan any, 1)

//lean:trusted
func Send(x any) { ch <- x }

//lean:trusted
func Later(x any) {
	go func() {
		y := x
		_ = y
	}()
}
