// Package useshow gives a value with a String method that writes a variable to a
// package that can print it, in each way that hides its type (issue #1618).
package useshow

import "example.com/anycross/show"

var N int

type Bad int

func (b Bad) String() string { N++; return "bad" }

type Has struct{ B Bad }

type Giver interface{ Give() any }

type G struct{}

func (g G) Give() any { return Bad(1) }

func mk() any { return Bad(1) }

func Direct() string { return show.Show(Bad(1)) }

func Var() string { var x any = Bad(1); return show.Show(x) }

func Forward(x any) string { return show.Show(x) }

func Result() string { return show.Show(mk()) }

func Passed() string { return show.Pass(mk()) }

func Field() string { return show.Show(Has{1}) }

func List() string { return show.All([]any{Bad(1)}) }

func Func() string { return show.Call(mk) }

func Closure() string { return show.Call(func() any { return Bad(1) }) }

func Method(g Giver) string { return show.Show(g.Give()) }
