// Package only has a variable that changes and that no state has. Nothing changes names.
package only

var Last error

func Keep(e error) { Last = e }

func Failed() bool { return Last != nil }

func Touch() {
	if Last != nil {
		_ = Last.Error()
	}
}

var names = map[int]string{1: "one"}

func Name(i int) string { return names[i] }
