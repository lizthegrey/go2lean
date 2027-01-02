// Package trustedheaderreject has values that show the capacity of a slice, in a place where the
// model has one result for the same arguments (issue #1076).
package trustedheaderreject

//lean:trusted
func Give(s []byte, f func(func() int)) { f(func() int { return len(s[:2]) }) }

type short struct{ s []byte }

//lean:trusted
func (e short) Error() string {
	if len(e.s[:2]) == 2 {
		return "a"
	}
	return "b"
}

//lean:trusted
func Fail() error { return short{make([]byte, 1)} }
