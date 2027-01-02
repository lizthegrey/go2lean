package p

// Go names that Lean has a constant or a library function for (issue #1831). Lean reads
// «false» as false, so a variable with that name hid the constant: F had a proof of `r`.

const no = 1 == 2

//lean:ensures !r
func F() (r bool) {
	{
		false := true
		_ = false
	}
	return false
}

//lean:ensures r
func Shadow() (r bool) {
	{
		true := false
		_ = true
	}
	return true
}

//lean:requires false
//lean:ensures !r
func Param(false bool) (r bool) { return no }

// T has the fields of a branch. The default of other is the constant false, not the field.
type T struct {
	false bool
	other bool
	true  *int
	conv  int
}

//lean:ensures !r
func Default() (r bool) {
	t := T{false: !no}
	return t.other
}

//lean:ensures r == !t.false
func (t T) Not() (r bool) { return true && !t.false }

// E has a field with the name of the function of the library that makes an error of a value.
type E struct {
	toErr error
	n     int
}

func (e E) Error() string { return "e" }

// Self gives e, and not its field.
func (e E) Self() error { return e }

func Nil() bool { return E{n: 1}.Self() == nil }
