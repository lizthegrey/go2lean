package regexpvar

import "regexp"

const digits = `[0-9]+`

// The patterns are constants, and nothing changes the variables: they are
// constants of the model.
var (
	number  = regexp.MustCompile(`^` + digits + `$`)
	escapes = regexp.MustCompile(`\\.`)
	comment = regexp.MustCompile(`/-[!-/]-/`)
	closes  = regexp.MustCompile(`a/-/b`)
	opens   = regexp.MustCompile(`a-/-b`)
	first   = regexp.MustCompile("a|ab")
)

//lean:ensures result == true
func Known() bool { return number != nil }

//lean:weak only the absence of a panic matters
func IsNumber(s string) bool { return number.MatchString(s) }

//lean:weak only the absence of a panic matters
func Unescape(s string) string {
	return escapes.ReplaceAllStringFunc(s, func(m string) string {
		if m == `\n` {
			return "\n"
		}
		return m
	})
}

//lean:weak only the absence of a panic matters
func Comment(s string) string {
	return comment.FindString(s) + closes.FindString(s) + opens.FindString(s)
}

//lean:weak only the absence of a panic matters
func First(s string) string { return first.FindString(s) }

// leftOut has no contract and a channel: the model leaves it out. It only
// reads the regexp.
func leftOut(c chan string) { c <- first.FindString("ab") }
