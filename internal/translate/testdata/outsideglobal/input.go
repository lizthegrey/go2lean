// Package outsideglobal calls the Error of a package-level variable that a caller sets (issue
// #1161), and of one that no function changes.
package outsideglobal

import "errors"

var count int

var last error

var fixed = errors.New("fixed")

func Reset() { count = 0 }

func Keep(e error) { last = e }

//lean:may_panic
//lean:ensures true
func Global() string { count = 1; return last.Error() }

//lean:ensures true
func OkFixed() string { count = 1; return fixed.Error() }
