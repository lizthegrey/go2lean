// Package ifaceconvertreject has values that become an interface value where the
// model has no conversion. Each was a model that Lean refused (issue #1906).
package ifaceconvertreject

import (
	"cmp"
	"net/http"
)

type Shape interface{ Area() int }

type Square struct{ N int }

func (s Square) Area() int { return s.N * s.N }

func (s Square) ServeHTTP(http.ResponseWriter, *http.Request) {}

func id[T any](x T) T { return x }

func two() (Square, bool) { return Square{N: 2}, true }

func ptr() (*Square, bool) { return nil, true }

// ReturnShape gives a Square as a Shape.
func ReturnShape() (Shape, bool) { return two() }

// ReturnNil gives a handler that is not nil in Go: it holds a nil pointer.
func ReturnNil() (http.Handler, bool) { return ptr() }

func Generic(s Square) http.Handler { return id[http.Handler](s) }

func Equal(s Square, x Shape) bool { return s == x }

func NotEqual(s Square, h http.Handler) bool { return h != s }

func Or(h http.Handler) http.Handler { return cmp.Or(h, http.NotFoundHandler()) }
