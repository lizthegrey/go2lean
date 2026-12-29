// Package recoveraddress has functions that recover from a panic after a trusted
// function wrote a field through the address of another one.
package recoveraddress

import "unsafe"

//lean:requires e != nil
//lean:ensures e != nil && *e == (old(*e) || panicking())
func recoverBlock(e *bool) {
	if recover() != nil {
		*e = true
	}
}

type words struct {
	at   [2]int
	a, b int
}

// poke writes b through the address of a.
//
//lean:trusted
//lean:requires w != nil
//lean:ensures w != nil
func poke(w *words) { *(*int)(unsafe.Add(unsafe.Pointer(&w.a), unsafe.Offsetof(w.b))) = 5 }

// Poke keeps no field after a panic: poke has the address of one.
//
//lean:requires w != nil
//lean:ensures w != nil
func Poke(w *words, i int) (bad bool) {
	defer recoverBlock(&bad)
	poke(w)
	w.at[i] = 1
	return false
}

// pokeAt writes a through the address of an element.
//
//lean:trusted
//lean:requires w != nil
//lean:ensures w != nil
func pokeAt(w *words) { unsafe.Slice(&w.at[0], 3)[2] = 5 }

// PokeAt is the same with the address of an element.
//
//lean:requires w != nil
//lean:ensures w != nil
func PokeAt(w *words, i int) (bad bool) {
	defer recoverBlock(&bad)
	pokeAt(w)
	w.at[i] = 1
	return false
}

//lean:trusted
//lean:requires w != nil
//lean:ensures w != nil && w.b == old(w.b)
func setAt(w *words) { w.at[0], w.a = w.b, 1 }

// SetAt keeps b: setAt has no address in the struct.
//
//lean:requires w != nil
//lean:ensures w != nil && w.b == old(w.b)
func SetAt(w *words, i int) (bad bool) {
	defer recoverBlock(&bad)
	setAt(w)
	w.at[i] = 1
	return false
}

//lean:trusted
//lean:requires w != nil
//lean:ensures w != nil
func pokeParen(w *words) { *(*int)(unsafe.Add(unsafe.Pointer(&(w).a), unsafe.Offsetof(w.b))) = 5 }

// PokeParen is the same with parentheses around the parameter.
//
//lean:requires w != nil
//lean:ensures w != nil
func PokeParen(w *words, i int) (bad bool) {
	defer recoverBlock(&bad)
	pokeParen(w)
	w.at[i] = 1
	return false
}
