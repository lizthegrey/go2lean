// Package unseenlibopen gives a function value that go2lean does not see to a struct of the
// library: each function can write the state, so it has no frame (issue #1151).
package unseenlibopen

import (
	"bufio"
	"net/http"
	"os"
	"os/exec"
)

//lean:heap
type P struct{ n int }

//lean:trusted
//lean:ensures true
func store(p *P, f func() error) int { c := exec.Command("x"); c.Cancel = f; c.Run(); return p.n }

//lean:trusted
//lean:ensures true
func pointer(p *P, f func() error) int {
	c := exec.Command("x")
	q := &c.Cancel
	*q = f
	c.Run()
	return p.n
}

//lean:trusted
//lean:ensures true
func literal(p *P, f func() error) int { c := &exec.Cmd{Cancel: f}; c.Run(); return p.n }

//lean:trusted
//lean:ensures true
func split(p *P, f func() error) int {
	s := bufio.NewScanner(os.Stdin)
	s.Split(func(d []byte, end bool) (int, []byte, error) { return 0, nil, f() })
	s.Scan()
	return p.n
}

//lean:trusted
//lean:ensures true
func slice(p *P, f func() error) int {
	cs := []*exec.Cmd{exec.Command("x")}
	cs[0].Cancel = f
	cs[0].Run()
	return p.n
}

//lean:trusted
//lean:ensures true
func alias(p *P, f func() error) int {
	c := http.Client{}
	d := &c
	d.CheckRedirect = func(*http.Request, []*http.Request) error { return f() }
	c.Get("x")
	return p.n
}

//lean:trusted
//lean:ensures true
func setter(p *P, f func() error) int {
	c := exec.Command("x")
	set := func(h func() error) { c.Cancel = h }
	set(f)
	c.Run()
	return p.n
}

//lean:trusted
//lean:ensures true
func result(p *P, f func() error) int {
	c := func() *exec.Cmd { return exec.Command("x") }()
	c.Run()
	return p.n
}

var last int

// Set lets a caller in another package write last.
func Set(v int) { last = v }
