package errcond

var lim = 3

type v struct{ n int }

//lean:requires x.n < lim
func (x v) Error() string {
	if x.n >= lim {
		panic("n")
	}
	return "v"
}

//lean:ensures true
func Set(n int) { lim = n }

//lean:ensures true
func G() error { return v{1} }

//lean:requires e != nil
//lean:ensures true
func F(e error) string { return e.Error() }
