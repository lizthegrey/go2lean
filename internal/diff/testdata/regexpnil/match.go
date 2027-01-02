// Package regexpnil compares the match of a regular expression with nil, for
// run-diff: with and without a match, a group that is not in the match, and a
// match of the empty text.
package regexpnil

import "regexp"

var (
	word  *regexp.Regexp
	empty *regexp.Regexp
)

func init() {
	word = regexp.MustCompile(`(a+)(b)?`)
	empty = regexp.MustCompile(`x*`)
}

func input(n uint8) string {
	return []string{"", "a", "ab", "b", "xx", "ba", "aab", "é"}[n%8]
}

func Strings(n uint8) (bool, bool, bool) {
	s := input(n)
	return word.FindStringSubmatch(s) == nil, word.FindStringIndex(s) == nil, word.FindStringSubmatchIndex(s) == nil
}

func Bytes(n uint8) (bool, bool, bool) {
	b := []byte(input(n))
	return word.FindSubmatch(b) == nil, word.FindIndex(b) == nil, word.FindSubmatchIndex(b) == nil
}

func Empty(n uint8) (bool, bool) {
	s := input(n)
	return empty.FindStringSubmatch(s) == nil, empty.FindStringIndex(s) == nil
}

func Group(n uint8) string {
	m := word.FindStringSubmatch(input(n))
	if m == nil {
		return "none"
	}
	return m[1] + "|" + m[2]
}
