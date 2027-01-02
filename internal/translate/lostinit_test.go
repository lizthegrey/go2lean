package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestLostInit has packages whose start-up code go2lean cannot translate, and tells if the
// model can have the wrong value of a variable that F reads (issue #1321).
func TestLostInit(t *testing.T) {
	const wait = "c := make(chan int, 1); c <- 1; "
	for _, tc := range []struct {
		code string
		bad  bool
	}{
		{"var N, T int\n\nfunc init() { helper() }\n\nfunc helper() { " + wait + "N = <-c }\n\nfunc init() { T = N * 2 }", true},
		{"var T = 1\n\nfunc init() { helper() }\n\nfunc helper() { " + wait + "T = <-c + 1 }", true},
		{"var T = 1\n\nfunc init() { one() }\n\nfunc one() { two() }\n\nfunc two() { " + wait + "T = <-c + 1 }", true},
		// The initial value of a variable runs code too.
		{"var N = f()\n\nvar T = 0\n\nfunc f() int { " + wait + "T = <-c; return 1 }", true},
		{"var N, T int\n\ntype M struct{ n int }\n\nfunc (M) String() string { " + wait + "N = <-c; return \"\" }\n\nvar _ = fmt.Sprint(M{})\n\nfunc init() { T = N * 2 }", true},
		{"var N, T int\n\nfunc helper() { " + wait + "N = <-c }\n\nvar hooks = []func(){helper}\n\nfunc init() { for _, h := range hooks { h() } }\n\nfunc init() { T = N * 2 }", true},

		{"var N int\n\nvar T = 2\n\nfunc init() { helper() }\n\nfunc helper() { " + wait + "N = <-c }", false},
		{"var N int\n\nvar T = 2\n\nfunc init() { helper() }\n\nfunc helper() { " + wait + "N = <-c + T }", false},
		{"var T = 2\n\nfunc init() { fmt.Println(\"a\") }", false},
		// A contract is about each value of a variable that a function changes.
		{"var T int\n\nfunc init() { helper() }\n\nfunc helper() { " + wait + "T = <-c }\n\n//lean:ensures true\nfunc Inc() { T++ }", false},
	} {
		src := "package p\n\nimport \"fmt\"\n\nvar _ = fmt.Sprint\n\n" + tc.code + "\n\n//lean:ensures true\nfunc F() int { return T }\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if tc.bad && (err == nil || !strings.Contains(err.Error(), "(issue #1321)")) || !tc.bad && err != nil {
			t.Errorf("%s\n\terror = %v, want an error: %v", tc.code, err, tc.bad)
		}
	}
}

// TestLostInitDep checks that the model of an imported package, where nothing has a
// contract, leaves out a function that reads such a variable.
func TestLostInitDep(t *testing.T) {
	dir := writeFiles(t, map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"dep/d.go": "package dep\n\nvar n int\n\nfunc init() { helper() }\n\nfunc helper() { c := make(chan int, 1); c <- 1; n = <-c }\n\nfunc N() int { return n }\n\nfunc One() int { return 1 }\n",
		"p/p.go":   "package p\n\nimport \"m/dep\"\n\n//lean:ensures true\nfunc F() int { return dep.N() }\n",
		"q/q.go":   "package q\n\nimport \"m/dep\"\n\n//lean:ensures true\nfunc F() int { return dep.One() }\n",
	})
	if _, err := Dir(filepath.Join(dir, "p"), Options{}); err == nil {
		t.Error("p: no error")
	}
	if _, err := Dir(filepath.Join(dir, "q"), Options{}); err != nil {
		t.Errorf("q: error = %v", err)
	}
}
