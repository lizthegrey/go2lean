package translate

import (
	"strings"
	"testing"
)

// TestIterPredeclared has a range over an iterator, for which go2lean writes return true and return
// false, in a program that declares a true or a false of its own (issue #1821). The loop stays as it
// is then, and that is an error.
func TestIterPredeclared(t *testing.T) {
	for _, tc := range []struct {
		name, decl, param, before, body string
		bad                             bool
	}{
		{"a constant of the package", "const true = 1 == 2", "", "", "", true},
		{"a local constant", "", "", "const false = 1 == 1; _ = false", "if x == 1 { break }", true},
		{"a local constant, continue", "", "", "const true = 1 == 2; _ = true", "if x == 1 { continue }", true},
		{"a variable", "", "", "true := false; _ = true", "", true},
		{"a variable, return", "", "", "false := true; _ = false", "if x == 1 { return 5 }", true},
		{"a variable in the body", "", "", "", "true := false; _ = true", true},
		{"a parameter", "", "true bool", "_ = true", "", true},
		{"none", "", "", "", "if x == 1 { continue }; if x == 2 { return 5 }", false},
		{"in another function", "func g() bool { true := false; return true }", "", "", "if x == 1 { break }", false},
		{"another name of the language", "", "", "len := 1; _ = len", "n += len", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := "package p\n\nimport \"iter\"\n\n" + tc.decl + `

func it() iter.Seq[int] {
	return func(yield func(int) bool) {
		if !yield(1) {
			return
		}
		yield(2)
	}
}

//lean:ensures 0 == 0
func F(` + tc.param + `) int {
	n := 0
	` + tc.before + `
	for x := range it() {
		` + tc.body + `
		n = n*10 + x
	}
	return n
}
`
			_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
			if tc.bad != (err != nil) || err != nil && !strings.Contains(err.Error(), "iter.Seq") {
				t.Errorf("error = %v, want an error: %v", err, tc.bad)
			}
		})
	}
}
