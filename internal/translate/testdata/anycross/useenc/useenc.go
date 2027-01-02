// Package useenc gives package enc a value whose MarshalJSON or MarshalText has an effect
// (issue #1667).
package useenc

import "example.com/anycross/enc"

var N int

type Bad struct{ X int }

func (Bad) MarshalJSON() ([]byte, error) { N++; return []byte("1"), nil }

type Txt struct{ X int }

func (Txt) MarshalText() ([]byte, error) { N++; return []byte("1"), nil }

func mk() any { return Bad{} }

func JSON() int { N = 0; enc.Enc(Bad{}); return N }

func Text() int { N = 0; enc.Enc(Txt{}); return N }

func XML() int { N = 0; enc.XML(Txt{}); return N }

func List() int { N = 0; enc.All([]any{Bad{}}); return N }

func Passed() int { N = 0; enc.Pass(Bad{}); return N }

func Result() int { N = 0; enc.Enc(mk()); return N }

func Param(x any) int { N = 0; enc.Enc(x); return N }

func Int() int { N = 0; enc.Enc(1); return N }
