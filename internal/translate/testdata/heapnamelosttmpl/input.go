// Package heapnamelosttmpl has a trusted function that gives a node to a template: it can
// give the memory of a field to a function of the program (issue #1095).
package heapnamelosttmpl

import (
	"io"
	"text/template"
)

//lean:heap
type N struct{ Xs []int }

//lean:trusted
//lean:ensures true
func render(p *N) (r []int) {
	f := template.FuncMap{"f": func(x []int) string { r = x; return "" }}
	template.Must(template.New("").Funcs(f).Parse("{{f .Xs}}")).Execute(io.Discard, p)
	return r
}
