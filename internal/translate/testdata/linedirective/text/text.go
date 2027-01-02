// Package text has a string with the text of a line directive, which is not one.
package text

const s = `
//line a.go:1
/*line b.go:2*/`

// Space gives the byte after the word line.
//
//lean:ensures result == ' '
func Space() byte { return s[7] }

// Two has a real directive.
//
//lean:ensures result == 2
func Two() int {
//line z.go:1
	return 2
}
