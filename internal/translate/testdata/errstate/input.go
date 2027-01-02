package errstate

// The program calls Error itself and makes no error of the type, so the method
// can use the state of the package (issue #827).

var n = 1

type E struct{ m string }

func (e E) Error() string {
	if n > 1 {
		return "b"
	}
	return e.m
}

//lean:ensures true
func Set() { n = 2 }

//lean:ensures true
func Direct() string { return E{"a"}.Error() }
