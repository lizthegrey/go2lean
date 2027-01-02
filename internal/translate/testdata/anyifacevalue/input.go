package anyifacevalue

// The value of an assertion to an interface of the package, on an any that can
// hold an error. An importing package can give an error of its own type that
// implements Coder, and Coder has no case for it (issue #1071).

type Coder interface{ Code() int }

type S struct{ N int }

func (s S) Code() int { return 7 }

type Mine struct{ N int }

func (m Mine) Error() string { return "mine" }

func Val(err error) int {
	var x any = err
	if c, ok := x.(Coder); ok && c != nil {
		return c.Code()
	}
	return 7
}

func Must(x any) int { return x.(Coder).Code() }

func Switch(x any) int {
	switch c := x.(type) {
	case Coder:
		return c.Code()
	case error:
		return 0
	}
	return 7
}

// The case error takes the errors, but another package can give a type of its own that
// implements Coder too (issue #1618).
func AfterError(x any) int {
	switch c := x.(type) {
	case error:
		return 0
	case Coder:
		return c.Code()
	}
	return 7
}

// Nothing implements Lone.
type Lone interface{ Lonely() int }

func Alone(x any) int {
	if l, ok := x.(Lone); ok {
		return l.Lonely()
	}
	return 7
}

// A later assignment gives an error.
func Later(err error) int {
	var x any = S{}
	x = err
	return x.(Coder).Code()
}

func Own() int {
	var x any = S{}
	x = Mine{}
	return x.(Coder).Code()
}

func two() (any, error) { return nil, nil }

func Two() int {
	var x any = S{}
	x, _ = two()
	return x.(Coder).Code()
}

func Decl() int {
	var x, _ = two()
	return x.(Coder).Code()
}

func Range(xs []any) int {
	var x any = S{}
	for _, x = range xs {
	}
	return x.(Coder).Code()
}

func RangeNew(xs []any) int {
	n := 0
	for _, x := range xs {
		n += x.(Coder).Code()
	}
	return n
}

func set(p *any, err error) { *p = err }

func Address(err error) int {
	var x any = S{}
	set(&x, err)
	return x.(Coder).Code()
}

func Closure(err error) int {
	var x any = S{}
	f := func() { x = err }
	f()
	return x.(Coder).Code()
}

func Result() (x any) {
	x = S{}
	return x.(Coder).Code()
}

// The error case of the same clause, and a case error of another switch.
func Clause(x any) int {
	switch x.(type) {
	case error:
		return 1
	}
	switch c := x.(type) {
	case Coder:
		return c.Code()
	}
	return 0
}

func RangeKey(m map[any]int) int {
	var x any = S{}
	for x = range m {
	}
	return x.(Coder).Code()
}

func Copied(y any) int {
	var x any = y
	return x.(Coder).Code()
}

// The := assigns to the parameter, which holds an error before it.
func Redeclared(x any) int {
	n := x.(Coder).Code()
	x, y := 3, 7
	_ = x
	return n + y
}

func RedeclaredValue(x any) int {
	c := x.(Coder)
	x, y := S{1}, 7
	_ = x
	return c.Code() + y
}

func RedeclaredOk(x any) int {
	if c, ok := x.(Coder); ok {
		return c.Code()
	}
	x, y := 3, 7
	_ = x
	return y
}

func Literal(err error) int {
	f := func(x any) int {
		n := x.(Coder).Code()
		x, y := S{1}, 7
		_ = x
		return n + y
	}
	return f(err)
}

func Converted(err error) int {
	x := any(err)
	return x.(Coder).Code()
}

func ConvertedTwice(y any) int {
	x := any(any(y))
	return x.(Coder).Code()
}

// A conversion to an error type is an error.
type Text string

func (t Text) Error() string { return string(t) }

func ConvertedError(s string) int {
	var x any = S{}
	x = Text(s)
	return x.(Coder).Code()
}
