// Package unseenlib uses structs of the library that hold only function values that go2lean knows (issue #1151).
package unseenlib

import (
	"bufio"
	"flag"
	"net/http"
	"os"
	"os/exec"
	"strings"
)

//lean:heap
type P struct{ n int }

//lean:trusted
//lean:ensures true
func tCmd() int { c := exec.Command("x"); c.Dir = "/"; c.Run(); return 0 }

//lean:may_panic
//lean:ensures true
func useCmd(p *P) int { _ = tCmd(); return p.n }

//lean:trusted
//lean:ensures true
func tCancel() int { c := exec.Command("x"); c.Cancel = func() error { return nil }; c.Run(); return 0 }

//lean:may_panic
//lean:ensures true
func useCancel(p *P) int { _ = tCancel(); return p.n }

//lean:trusted
//lean:ensures true
func tClient() int { c := &http.Client{}; c.Get("x"); return 0 }

//lean:may_panic
//lean:ensures true
func useClient(p *P) int { _ = tClient(); return p.n }

//lean:trusted
//lean:ensures true
func tDefault() int { http.DefaultClient.Get("x"); return 0 }

//lean:may_panic
//lean:ensures true
func useDefault(p *P) int { _ = tDefault(); return p.n }

//lean:trusted
//lean:ensures true
func tScan() int { s := bufio.NewScanner(os.Stdin); s.Split(bufio.ScanWords); s.Scan(); return 0 }

//lean:may_panic
//lean:ensures true
func useScan(p *P) int { _ = tScan(); return p.n }

//lean:trusted
//lean:ensures true
func tRequest() int { r, _ := http.NewRequest("GET", "x", nil); http.DefaultClient.Do(r); return 0 }

//lean:may_panic
//lean:ensures true
func useRequest(p *P) int { _ = tRequest(); return p.n }

var last int

// The functions below keep their frame.

//lean:ensures true
func flags(p *P, args []string) int {
	fs := flag.NewFlagSet("t", flag.ContinueOnError)
	var n int
	fs.IntVar(&n, "n", 1, "")
	err := fs.Parse(args)
	if err != nil {
		return 0
	}
	last = n
	return n
}

//lean:ensures true
func scan(text string) int {
	last = 0
	s := bufio.NewScanner(strings.NewReader(text))
	if s.Scan() {
		return 1
	}
	return 0
}
