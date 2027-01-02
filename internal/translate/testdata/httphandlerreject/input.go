// Package httphandlerreject has uses of an http.Handler that the model cannot
// have: it knows only whether a handler is nil (issue #1906).
package httphandlerreject

import (
	"fmt"
	"net/http"
	"reflect"
	"slices"
)

//lean:ensures true
func Same(a, b http.Handler) bool { return a == b }

//lean:ensures true
func Call(h http.Handler, w http.ResponseWriter, r *http.Request) { h.ServeHTTP(w, r) }

//lean:ensures true
func Value(h http.Handler) bool { f := h.ServeHTTP; return f != nil }

//lean:ensures true
func Assert(h http.Handler) bool { _, ok := h.(http.HandlerFunc); return ok }

//lean:ensures true
func Switch(h http.Handler) int {
	switch h.(type) {
	case nil:
		return 0
	case *http.ServeMux:
		return 1
	}
	return 2
}

//lean:ensures true
func ToAny(h http.Handler) any { return h }

//lean:ensures true
func Print(h http.Handler) string { return fmt.Sprintf("%v", h) }

type K struct{ h http.Handler }

//lean:ensures true
func SameK(a, b K) bool { return a == b }

//lean:ensures true
func Key(m map[http.Handler]int, h http.Handler) int { return m[h] }

//lean:ensures true
func Arr(a, b [1]http.Handler) bool { return a == b }

type mine struct{ n int }

func (m mine) ServeHTTP(http.ResponseWriter, *http.Request) {}

//lean:ensures true
func Mine() http.Handler { return mine{1} }

//lean:ensures true
func MinePtr(m *mine) http.Handler { var h http.Handler = m; return h }

//lean:ensures true
func Conv(f func(http.ResponseWriter, *http.Request)) http.Handler { return http.HandlerFunc(f) }

type other interface {
	ServeHTTP(http.ResponseWriter, *http.Request)
}

//lean:ensures true
func Other(h http.Handler) other { return h }

//lean:ensures true
func Back(h other) http.Handler { return h }

//lean:ensures true
func AnyEq(h http.Handler, x any) bool { return x == h }

type gen[T comparable] struct{ v T }

//lean:ensures true
func geq[T comparable](a, b T) bool { return a == b }

//lean:ensures true
func Gen(a, b http.Handler) bool { return geq(a, b) }

//lean:ensures true
func Sw(a, b http.Handler) int {
	switch a {
	case b:
		return 1
	}
	return 0
}

type Named http.Handler

//lean:ensures true
func NamedEq(a Named) bool { return a == nil }

//lean:ensures true
func Has(hs []http.Handler, h http.Handler) bool { return slices.Contains(hs, h) }

//lean:ensures true
func Eq(a, b []http.Handler) bool { return slices.Equal(a, b) }

//lean:ensures true
func Deep(a, b []http.Handler) bool { return reflect.DeepEqual(a, b) }

type N struct{ k K }

//lean:ensures true
func SameN(a, b N) bool { return a == b }

//lean:ensures true
func KeyK(m map[K]int, k K) int { return m[k] }

//lean:ensures result == h
func Spec(h http.Handler) http.Handler { return h }

//lean:ensures result == k
func SpecK(k K) K { return k }

//lean:trusted
//lean:ensures result == 0
func Run(h http.Handler) int { h.ServeHTTP(nil, nil); return 0 }
