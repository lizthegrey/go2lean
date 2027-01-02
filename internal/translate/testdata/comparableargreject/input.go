// Package comparableargreject has type arguments that generic code compares
// with ==, where the model compares other things than Go (issue #1122).
package comparableargreject

import (
	"errors"
	"time"
)

type S struct{ N int }

type WithPtr struct{ P *S }

func Eq[T comparable](a, b T) bool { return a == b }

func Through[T comparable](a, b T) bool { return Eq(a, b) }

type Box[T comparable] struct{ v T }

func (x Box[T]) Eq(b T) bool { return x.v == b }

type Holder struct{ e [1]Box[*int] }

func Ptr() bool { return Eq(&S{1}, &S{1}) }

func Explicit(p *S) bool { return Eq[*S](p, p) }

func Nested() bool { return Through(WithPtr{&S{1}}, WithPtr{&S{1}}) }

func Error() bool { return Eq(errors.New("a"), errors.New("a")) }

func Any(a, b any) bool { return Eq(a, b) }

func Time(t time.Time) bool { return Eq(t, t.UTC()) }

func InBox(p *S) bool { return Box[*S]{p}.Eq(p) }

func Float(f float64) bool { return Box[float64]{f}.Eq(f) }
