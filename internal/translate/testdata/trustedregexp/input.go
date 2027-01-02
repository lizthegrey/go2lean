// Package trustedregexp has //lean:trusted functions that get a pointer to a
// value of the standard library that code can change, and pointers that go
// through a variable with the type of an interface. If the body can write it,
// the function gives the final value back (issue #1297).
package trustedregexp

import (
	"encoding"
	"encoding/json"
	"flag"
	"io"
	"regexp"
	"strings"
	"time"
)

type P struct{ X int }

func (p *P) Write(b []byte) (int, error) { p.X = len(b); return len(b), nil }

// These write.

//lean:trusted
func Unmarshal(re *regexp.Regexp) { _ = re.UnmarshalText([]byte("b")) }

//lean:trusted
func Longest(re *regexp.Regexp) { re.Longest() }

//lean:trusted
func TextVar(re *regexp.Regexp) {
	flag.NewFlagSet("f", flag.ContinueOnError).TextVar(re, "n", regexp.MustCompile("b"), "u")
}

//lean:trusted
func JSON(re *regexp.Regexp) { _ = json.Unmarshal([]byte(`"b"`), re) }

//lean:trusted
func Interface(re *regexp.Regexp) {
	var u encoding.TextUnmarshaler = re
	_ = u.UnmarshalText([]byte("b"))
}

//lean:trusted
func Elem(res []*regexp.Regexp) { res[0].Longest() }

//lean:trusted
func Replacer(r *strings.Replacer) {
	f := func(p *strings.Replacer) { *p = *strings.NewReplacer("a", "c") }
	f(r)
}

//lean:trusted
func Asserted(p *P) {
	var w io.Writer = p
	w.(*P).X = 5
}

//lean:trusted
func Assigned(p *P) {
	var w io.Writer
	w = p
	w.(*P).X = 5
}

// These only read.

//lean:trusted
func Match(re *regexp.Regexp, s string) bool { return re.MatchString(s) && re.NumSubexp() == 0 }

//lean:trusted
func Find(re *regexp.Regexp, b []byte) int { return len(re.Find(b)) + len(re.SubexpNames()) }

//lean:trusted
func Upper(re *regexp.Regexp, b []byte) string {
	return string(re.ReplaceAllFunc(b, func(p []byte) []byte { return p }))
}

//lean:trusted
func Any(res []*regexp.Regexp, s string) bool {
	for _, re := range res {
		if re.MatchString(s) {
			return true
		}
	}
	return false
}

//lean:trusted
func Replace(r *strings.Replacer, s string) string { return r.Replace(s) }

//lean:trusted
func Date(loc *time.Location) int { return time.Date(2020, 1, 1, 0, 0, 0, 0, loc).In(loc).Day() }

//lean:ensures true
func Run(s string) bool {
	re := regexp.MustCompile("a")
	before := Match(re, s)
	Unmarshal(re)
	return before == re.MatchString(s)
}
