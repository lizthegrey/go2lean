// Package trustedlibvalue has trusted functions that give a //lean:heap node to a function
// of the standard library that is a value (issue #1166): the model says nothing of the node
// after the call. The function Hook has no such value, and only reads the node.
package trustedlibvalue

import (
	"encoding/json"
	"reflect"
	"strings"
)

//lean:heap
type P struct{ N int }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func Var(p *P) { f := json.Unmarshal; f([]byte(`{"N":40}`), p) }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func Method(p *P) { f := json.NewDecoder(strings.NewReader(`{"N":40}`)).Decode; f(p) }

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func Expr(p *P) {
	f := (*json.Decoder).Decode
	f(json.NewDecoder(strings.NewReader(`{"N":40}`)), p)
}

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func Field(p *P) {
	x := struct{ f func(any) reflect.Value }{reflect.ValueOf}
	x.f(p).Elem().Field(0).SetInt(40)
}

//lean:trusted
//lean:requires p != nil
//lean:ensures result == p.N
func Hook(p *P, f func(int) int) int { _ = f(1); return p.N }
