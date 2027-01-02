package regexpvarreject

import "regexp"

var (
	// The model leaves Loosen out, and it changes the regexp.
	longest = regexp.MustCompile("a|ab")
	// A second name of the pointer can change it.
	alias = regexp.MustCompile("a|ab")
	arg   = regexp.MustCompile("a|ab")
	boxed = regexp.MustCompile("a|ab")
	text  = regexp.MustCompile("a|ab")
	names = regexp.MustCompile("(?P<x>a)")
	// A copy has the same slice of names.
	copied = regexp.MustCompile("(?P<x>a)")
	deref  = regexp.MustCompile("a|ab")
	value  = regexp.MustCompile("a|ab")
	// Another package can change it.
	Exported = regexp.MustCompile("a|ab")
	// The program panics when it starts.
	bad = regexp.MustCompile("(")
	// The model does not have this syntax.
	flags = regexp.MustCompile("(?i)a")
	// The pattern is not a constant.
	call = regexp.MustCompile(regexp.QuoteMeta("a"))
	// The result can be an interface.
	iface interface{ MatchString(string) bool } = regexp.MustCompile("a")
)

func Loosen(c chan int) { longest.Longest(); <-c }

func second(c chan int) { p := alias; p.Longest(); <-c }

func loosen(re *regexp.Regexp) { re.Longest() }

func third(c chan int) { loosen(arg); <-c }

func fourth(c chan any) { c <- boxed }

func fifth(c chan int) { _ = text.UnmarshalText([]byte("b")); <-c }

func sixth(c chan int) { names.SubexpNames()[1] = "y"; <-c }

func copies(c chan int) { copied.Copy().SubexpNames()[1] = "y"; <-c }

func seventh(c chan int) { *deref = *regexp.MustCompile("b"); <-c }

func eighth(c chan func()) { c <- value.Longest }

//lean:weak only the absence of a panic matters
func Use(s string) bool {
	return longest.MatchString(s) || alias.MatchString(s) || arg.MatchString(s) || boxed.MatchString(s) ||
		text.MatchString(s) || names.MatchString(s) || copied.MatchString(s) || deref.MatchString(s) || value.MatchString(s) ||
		Exported.MatchString(s) || bad.MatchString(s) || flags.MatchString(s) || call.MatchString(s) ||
		iface.MatchString(s)
}
