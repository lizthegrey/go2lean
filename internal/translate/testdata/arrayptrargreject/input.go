// Package arrayptrargreject has calls with p[:] where something else can have
// the memory of the array.
package arrayptrargreject

type keeper struct {
	b []byte
	p *[4]byte
}

func set(k int, b []byte) { b[0] = byte(k) }

func both(p *[4]byte, b []byte) byte {
	b[0] = 1
	return p[0]
}

// Both gives the array two times.
func Both(p *[4]byte) byte { return both(p, p[:]) }

func elem(p *byte, b []byte) byte {
	b[0] = 1
	return *p
}

// Elem gives an element too.
func Elem(p *[4]byte) byte { return elem(&p[0], p[:]) }

func read(a []byte, b []byte) byte {
	b[0] = 1
	return a[0]
}

// Read gives the array to a parameter that is read, and to one that is written.
func Read(p *[4]byte) byte { return read(p[:], p[:]) }

func (k *keeper) hold(b []byte) { k.b = b }

// Keep gives the array to a method that keeps it.
func Keep(k *keeper) {
	p := new([4]byte)
	k.hold(p[:])
	p[0] = 2
}

// Stored has another name for the array in a field.
func Stored(k *keeper) byte {
	p := new([4]byte)
	k.p = p
	set(1, p[:])
	return k.p[0]
}

func tail(k int, b []byte) []byte { return b[k:] }

// Result gives the array to a function that gives a part of it back.
func Result() byte {
	p := new([4]byte)
	b := tail(1, p[:])
	p[1] = 2
	return b[0]
}

// Later runs the call at the end.
func Later(p *[4]byte) {
	defer set(1, p[:])
	p[0] = 2
}

// Part gives a part of the array.
func Part(p *[4]byte) { set(1, p[1:3]) }

var global [4]byte

// Global writes a variable of the package.
func Global() {
	p := &global
	set(1, p[:])
}
