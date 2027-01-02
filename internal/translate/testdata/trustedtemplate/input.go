// Package trustedtemplate has trusted functions that fill a template. Its text can print an
// address in the data (issue #1956).
package trustedtemplate

import "text/template"

type Data struct {
	X *int
	S string
}

// Sink keeps what it gets in a string.
type Sink struct{ s string }

func (w *Sink) Write(p []byte) (int, error) { w.s += string(p); return len(p), nil }

// Address is an input (GoIO).
//
//lean:trusted
//lean:ensures true
func Address() string {
	var b Sink
	x := 1
	_ = template.Must(template.New("a").Parse(`{{printf "%p" .X}}`)).Execute(&b, Data{X: &x})
	return b.s
}

// Text has no address in the data, so it gives the same for the same arguments (GoM).
//
//lean:trusted
//lean:ensures true
func Text(s string, n int) string {
	var b Sink
	_ = template.Must(template.New("a").Parse(`{{.S}} {{.N}}`)).Execute(&b, struct {
		S string
		N int
	}{s, n})
	return b.s
}
