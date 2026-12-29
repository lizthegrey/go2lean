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

// addr gives the address, and is not trusted.
//
//lean:requires w != nil
func addr(w *words) *int { return &w.a }

//lean:trusted
//lean:requires w != nil
//lean:ensures w != nil
func pokeHelper(w *words) {
	*(*int)(unsafe.Add(unsafe.Pointer(addr(w)), unsafe.Offsetof(w.b))) = 5
}

// PokeHelper is the same with an address from another function, which it calls too.
//
//lean:requires w != nil
//lean:ensures w != nil
func PokeHelper(w *words, i int) (bad bool) {
	defer recoverBlock(&bad)
	_ = *addr(w)
	pokeHelper(w)
	w.at[i] = 1
	return false
}

//lean:trusted
//lean:requires w != nil
//lean:ensures w != nil
func clearAt(w *words) { clear(w.at[:]) }

// ClearAt keeps no field: a slice of the array is an address in the struct.
//
//lean:requires w != nil
//lean:ensures w != nil
func ClearAt(w *words, i int) (bad bool) {
	defer recoverBlock(&bad)
	clearAt(w)
	w.at[i] = 1
	return false
}

type cell struct{ n int }

//lean:requires c != nil
func (c *cell) set() { c.n = 5 }

type cells struct {
	c  cell
	b  int
	xs []int
	at [2]int
}

//lean:trusted
//lean:requires w != nil
//lean:ensures w != nil
func setCell(w *cells) { w.c.set() }

// SetCell keeps no field: a method of a field gets the address of the field.
//
//lean:requires w != nil
//lean:ensures w != nil
func SetCell(w *cells, i int) (bad bool) {
	defer recoverBlock(&bad)
	setCell(w)
	w.at[i] = 1
	return false
}

//lean:trusted
//lean:requires w != nil
//lean:ensures w != nil && w.b == old(w.b)
func setElem(w *cells) {
	if len(w.xs) > 0 {
		*(&w.xs[0]) = 5
	}
}

// SetElem keeps b: an element of a slice is not in the struct.
//
//lean:requires w != nil
//lean:ensures w != nil && w.b == old(w.b)
func SetElem(w *cells, i int) (bad bool) {
	defer recoverBlock(&bad)
	setElem(w)
	w.at[i] = 1
	return false
}

type nested struct {
	c  cell
	b  int
	at [2]int
}

//lean:trusted
//lean:requires w != nil
//lean:ensures w != nil
func pokeNested(w *nested) { *(*int)(unsafe.Add(unsafe.Pointer(&w.c.n), unsafe.Offsetof(w.b))) = 5 }

// PokeNested keeps no field: the address of a part of a field is in the struct too.
//
//lean:requires w != nil
//lean:ensures w != nil
func PokeNested(w *nested, i int) (bad bool) {
	defer recoverBlock(&bad)
	pokeNested(w)
	w.at[i] = 1
	return false
}
