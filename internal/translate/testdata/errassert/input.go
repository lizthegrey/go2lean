// Package errassert asserts an error to an interface that error types of the package
// implement: c is the error, and a call of its method is a switch on the types.
package errassert

// errAs_causer has the name that go2lean would use.
func errAs_causer() {}

type causer interface{ Cause() error }

// multi has a method with each form of parameters.
type multi interface {
	Cause() error
	Put(n, _ int, more ...string) (int, string)
	Nop()
}

type withMessage struct {
	cause error
	msg   string
}

//lean:requires w != nil
func (w *withMessage) Error() string { return w.msg }

//lean:requires w != nil
func (w *withMessage) Cause() error { return w.cause }

//lean:requires w != nil
func (w *withMessage) Put(n, _ int, more ...string) (int, string) { return n + len(more), w.msg }

func (w *withMessage) Nop() {}

// code is an error and has Cause as a value, so *code has it too.
type code string

func (c code) Error() string { return string(c) }

func (c code) Cause() error { return nil }

//lean:ensures true
func Has(err error) bool {
	_, ok := err.(causer)
	return ok
}

//lean:may_panic
func Cause(err error) error {
	type causer interface {
		Cause() error
	}
	for range 3 {
		cause, ok := err.(causer)
		if !ok {
			break
		}
		err = cause.Cause()
	}
	return err
}

//lean:may_panic
func All(err error) (int, string) {
	if m, ok := err.(multi); ok && m != nil {
		m.Nop()
		return m.Put(1, 2, "a", "b")
	}
	return 0, ""
}
