// Package enc gives an any to functions of the library that call its methods.
package enc

import (
	"encoding/json"
	"encoding/xml"
)

//lean:trusted
//lean:ensures true
func Enc(x any) { json.Marshal(x) }

//lean:trusted
//lean:ensures true
func XML(x any) { xml.Marshal(x) }

//lean:trusted
//lean:ensures true
func All(xs []any) { json.Marshal(xs) }

func Pass(x any) { Enc(x) }
