// Package regexpnil compares the match of a regular expression with nil: it is
// nil, or it has an element, so the comparison is exact.
package regexpnil

import "regexp"

var re *regexp.Regexp

func init() { re = regexp.MustCompile(`^(a+)(b*)$`) }

// Groups can index the match after the comparison.
//
//lean:ensures true
func Groups(s string) (string, bool) {
	m := re.FindStringSubmatch(s)
	if m == nil {
		return "", false
	}
	return m[1] + m[2], true
}

//lean:ensures true
func Indexes(s string) (bool, bool, bool) {
	return re.FindStringIndex(s) == nil, re.FindStringSubmatchIndex(s) != nil, re.FindStringSubmatch(s) == nil
}

//lean:ensures true
func Bytes(b []byte) (bool, bool, bool) {
	return re.FindIndex(b) == nil, re.FindSubmatchIndex(b) != nil, re.FindSubmatch(b) == nil
}

func match(s string) []string { return re.FindStringSubmatch(s) }

// Through has the match through a function of the package.
//
//lean:ensures true
func Through(s string) bool { return match(s) != nil }

// Part can be empty and not nil, so the comparison is still an input.
//
//lean:ensures true
func Part(s string) bool { return re.FindStringSubmatch(s)[:0] == nil }

// Find gives an empty slice that is not nil for a match of the empty text, so
// the comparison is still an input.
//
//lean:ensures true
func Find(b []byte) bool { return re.Find(b) == nil }
