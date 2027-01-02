// Package heapnamelostvar has trusted functions that give a node to a function in a
// package-level variable, and to the library, which gives the address of a field to a
// method (issue #1095).
package heapnamelostvar

import (
	"encoding/json"
	"io"
	"text/template"
)

type C struct{ V int }

func (c *C) MarshalJSON() ([]byte, error) { kept = append(kept, &c.V); return nil, nil }

var kept []*int

//lean:heap
type P struct{ C C }

type H struct{ q *int }

//lean:trusted
//lean:ensures true
func byField(p *P) int { json.Marshal(p); return len(kept) }

var hook = func(p *P) H { return H{} }

//lean:trusted
//lean:ensures true
func byHook(p *P) H { return hook(p) }

//lean:trusted
//lean:ensures true
func templ(p *P) (h H) {
	f := template.FuncMap{"f": func(x any) string { return "" }}
	template.Must(template.New("").Funcs(f).Parse("{{f .}}")).Execute(io.Discard, p)
	return h
}
