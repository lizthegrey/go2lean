package errtextcontractreject

var calls int

// Count is an error with a method that writes a variable, which the model
// does not run. So a contract cannot have the text of an error.
type Count struct{ f func() }

func (c Count) Error() string {
	calls++
	return "count"
}

//lean:ensures err == nil || len(err.Error()) >= 0
func Any(err error) int { return calls }

// T is not an error, but a struct with a method of the same name.
type T struct{ n int }

func (t T) Error(n int) string { return "t" }

//lean:ensures t.Error(1) == "t"
func Other(t T) int { return t.n }

//lean:ensures c.Error() == "count"
func Concrete(c Count) int { return 1 }
