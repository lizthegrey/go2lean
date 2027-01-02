// Package printer prints an interface value in its start-up code. The package
// has one type for it, and a package that imports it can have others.
package printer

import "fmt"

// Name is a value with a text.
type Name interface{ String() string }

type fixed struct{}

func (fixed) String() string { return "fixed" }

// First is a Name.
var First Name = fixed{}

// Text is the text of First.
var Text = fmt.Sprint(First)
