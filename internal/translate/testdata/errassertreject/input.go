// Package errassertreject has assertions of an error to an interface that go2lean
// does not translate.
package errassertreject

import "time"

type causer interface{ Cause() error }

type E struct {
	cause error
	n     int
}

//lean:requires e != nil
func (e *E) Error() string { return "E" }

//lean:requires e != nil
func (e *E) Cause() error { return e.cause }

func (e *E) Timeout() bool { return true }

//lean:requires e != nil
func (e *E) Set(n int) { e.n = n }

//lean:may_block
func (e *E) Wait() {
	for {
	}
}

func (e *E) Now() time.Time { return time.Now() }

//lean:decreases 1
func (e *E) Deep(err error) int {
	if d, ok := err.(deeper); ok {
		return d.Deep(nil)
	}
	return 0
}

type deeper interface{ Deep(err error) int }

type setter interface{ Set(n int) }

type clock interface{ Now() time.Time }

type waiter interface{ Wait() }

type timeout interface{ Timeout() bool }

type embeds interface{ causer }

func use(c causer) {}

//lean:ensures true
func NoOk(err error) error { return err.(causer).Cause() }

//lean:ensures true
func Switch(err error) error {
	switch c := err.(type) {
	case causer:
		return c.Cause()
	}
	return nil
}

//lean:ensures true
func Escapes(err error) {
	if c, ok := err.(causer); ok {
		use(c)
	}
}

//lean:ensures true
func MethodValue(err error) func() error {
	if c, ok := err.(causer); ok {
		return c.Cause
	}
	return nil
}

//lean:ensures true
func Again(err error) bool {
	c, ok := err.(causer)
	c, ok = err.(causer)
	return c != nil && ok
}

//lean:ensures true
func Literal(err error) func() error {
	return func() error {
		if c, ok := err.(causer); ok {
			return c.Cause()
		}
		return nil
	}
}

//lean:ensures true
func Deferred(err error) {
	if c, ok := err.(causer); ok {
		defer c.Cause()
	}
}

//lean:ensures true
func Setter(err error) {
	if s, ok := err.(setter); ok {
		s.Set(1)
	}
}

//lean:ensures true
func Clock(err error) bool {
	if c, ok := err.(clock); ok {
		return c.Now().IsZero()
	}
	return false
}

//lean:ensures true
func Timeout(err error) bool {
	_, ok := err.(timeout)
	return ok
}

//lean:ensures true
func Embeds(err error) bool {
	c, ok := err.(embeds)
	return ok && c.Cause() == nil
}

//lean:ensures true
func LocalTypes(err error) bool {
	type time int
	type local interface{ Now() time }
	_, ok := err.(local)
	return ok
}

//lean:ensures true
func Deep(err error) int {
	if d, ok := err.(deeper); ok {
		return d.Deep(nil)
	}
	return 0
}

//lean:may_block
//lean:ensures true
func Waits(err error) {
	for {
		if w, ok := err.(waiter); ok {
			w.Wait()
		}
	}
}

func step(err error) error {
	if c, ok := err.(causer); ok {
		return c.Cause()
	}
	return nil
}

// Value uses step as a function value: the model can lose that step stops.
//
//lean:may_panic
//lean:ensures true
func Value(err error) error {
	f := step
	return f(err)
}
