// Package lib has functions that print a value, and others that only move it.
package lib

import "fmt"

type G[T any] struct{ V T }

func Mk[T any](x T) G[T] { return G[T]{x} }

//lean:trusted
func (g G[T]) Show() string { return fmt.Sprint(g.V) }

type Tag[T any] struct{ n int }

func MkTag[T any](x T) Tag[T] { return Tag[T]{1} }

//lean:trusted
func (g Tag[T]) Show() string { var x T; return fmt.Sprint(x) }

type H struct{ X any }

func Hold(x any) H { return H{x} }

//lean:trusted
func (h H) Show() string { return fmt.Sprint(h.X) }

func Fill(h *H, x any) { h.X = x }

func Apply(f func(any) string, x any) string { return f(x) }

func Id(x any) any { return x }

//lean:trusted
func Show(x any) string { return fmt.Sprint(x) }

//lean:trusted
func Shower() func(any) string { return put }

func put(x any) string { fmt.Println(x); return "" }

func Size(x any) int { return 1 }

type L struct{ Xs []any }

func (l *L) Add(x any) { l.Xs = append(l.Xs, x) }

func (l *L) Size() int { return len(l.Xs) }

// Text calls the Error method itself, and not through fmt.
//
//lean:trusted
func Text(e error) string { return e.Error() }

// Pass calls a function that prints.
func Pass(x any) string { return Show(x) }

func Each(l *L, f func(x any)) {
	for _, x := range l.Xs {
		f(x)
	}
}

// Boom gives x to the code that recovers.
func Boom(x any) int { panic(x) }

//lean:trusted
func Safe(f func() int) (s string) {
	defer func() { s = fmt.Sprint(recover()) }()
	f()
	return ""
}
