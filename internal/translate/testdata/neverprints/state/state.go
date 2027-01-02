// Package state calls a method that prints the value, through an interface that package hand
// gives back. No call is an error, as the state can change in the model of each function.
package state

import "example.com/neverprints/hand"

var N int

type Bad int

func (b Bad) String() string { N++; return "bad" }

//lean:trusted
//lean:ensures true
func Call() {
	_ = hand.Mk(Bad(1)).Show()
}

//lean:trusted
//lean:ensures true
func Range() {
	for _, v := range hand.Mks(Bad(1)) {
		_ = v.Show()
	}
}

//lean:trusted
//lean:ensures true
func Field() {
	_ = hand.MkW(Bad(1)).S.Show()
}

//lean:trusted
//lean:ensures true
func Filled() {
	var v hand.Shower
	hand.Fill(&v, Bad(1))
	_ = v.Show()
}

//lean:trusted
//lean:ensures true
func Value() {
	f := hand.Mk(Bad(1)).Show
	_ = f()
}

//lean:trusted
//lean:ensures true
func Generic() {
	_ = hand.MkG(Bad(1)).Show()
}

//lean:trusted
//lean:ensures true
func Error() {
	_ = hand.MkErr(Bad(1)).Error()
}

//lean:trusted
//lean:ensures true
func ErrorValue() {
	f := hand.MkErr(Bad(1)).Error
	_ = f()
}
