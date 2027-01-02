// Package trust calls package ways in trusted functions, where a call with no model is no error.
package trust

import "example.com/neverprints/ways"

var N int

type Bad int

func (b Bad) String() string { N++; return "bad" }

//lean:trusted
//lean:ensures true
func Anon() bool { ways.Anon(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Switch() bool { ways.Switch(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func MethodExpr() bool { ways.MethodExpr(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func MethodValue() bool { ways.MethodValue(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Embedded() bool { ways.Embedded(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Reflect() bool { ways.Reflect(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func ReflectIndex() bool { ways.ReflectIndex(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Closure() bool { ways.Closure(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Table() bool { ways.Table(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Variable() bool { ways.Variable(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Deferred() bool { ways.Deferred(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Error() bool { ways.Error(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Writer() bool { ways.Writer(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Log() bool { ways.Log(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func JSON() bool { ways.JSON(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Template() bool { ways.Template(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Hook() bool { ways.Hook(Bad(1)); return true }

//lean:trusted
//lean:ensures true
func Iterator() bool { ways.Iterator(Bad(1)); return true }
