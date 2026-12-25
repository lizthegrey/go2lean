package regexpzero

import "regexp"

// A limit of zero returns nil before Go needs a compiled program. The submatch
// forms are not here: since Go 1.27 they panic for a nil receiver.
func Strings(s string) int {
	var re *regexp.Regexp
	return len(re.FindAllString(s, 0)) + len(re.FindAllStringIndex(s, 0))
}

func Indices(b []byte) int {
	var re *regexp.Regexp
	return len(re.FindAllIndex(b, 0)) + len(re.FindAll(b, 0))
}

// Submatches has a receiver that is not nil.
func Submatches(s string) int {
	re := regexp.MustCompile("(a)|b")
	return len(re.FindAllStringSubmatch(s, 0)) + len(re.FindAllStringSubmatchIndex(s, 0)) +
		len(re.FindAllSubmatch([]byte(s), 0)) + len(re.FindAllSubmatchIndex([]byte(s), 0))
}

// Nonzero limits still dereference the nil receiver and panic.
//
//lean:may_panic
func Nonzero(s string) int {
	var re *regexp.Regexp
	return len(re.FindAllString(s, -1))
}
