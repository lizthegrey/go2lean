// Package arraymovereject has a slice of a local array in a struct, where the
// array has another name or a use after that.
package arraymovereject

type box struct {
	b []byte
	n int
}

type two struct{ a, b []byte }

type ptrs struct{ p [2]*int }

func set(b *box) { b.b[0] = 9 }

func fill(b []byte) int { b[0] = 7; return 1 }

func After(v byte) byte {
	var buf [4]byte
	x := box{b: buf[:]}
	buf[0] = v
	return x.b[0]
}

func Whole(v byte) byte {
	var buf [4]byte
	x := box{b: buf[:]}
	buf = [4]byte{v}
	return x.b[0]
}

func Read(v byte) byte {
	var buf [4]byte
	x := box{b: buf[:]}
	set(&x)
	return buf[0]
}

func Loop(n int) byte {
	var buf [4]byte
	r := byte(0)
	//lean:invariant 0 <= i
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		x := box{b: buf[:]}
		r += x.b[0]
		set(&x)
	}
	return r
}

func Twice(v byte) byte {
	var buf [4]byte
	x := two{a: buf[:], b: buf[:]}
	x.a[0] = v
	return x.b[0]
}

func Same() byte {
	var buf [4]byte
	x := box{b: buf[:], n: fill(buf[:])}
	return x.b[0]
}

func Ptr() byte {
	var buf [4]byte
	p := &buf
	x := box{b: buf[:]}
	p[0] = 3
	return x.b[0]
}

func View() byte {
	var buf [4]byte
	y := buf[:2]
	x := box{b: buf[:]}
	y[0] = 3
	return x.b[0]
}

func Clos() byte {
	var buf [4]byte
	f := func() { buf[0] = 1 }
	x := box{b: buf[:]}
	f()
	return x.b[0]
}

func Goto(n int) byte {
	var buf [4]byte
	i := 0
	r := byte(0)
	//lean:invariant 0 <= i
	//lean:decreases n - i
again:
	x := box{b: buf[:]}
	r += x.b[0]
	set(&x)
	i++
	if i < n {
		goto again
	}
	return r
}

func Bound(v byte) byte {
	var buf [4]byte
	x := box{b: buf[buf[0]:]}
	x.b[0] = v
	return x.b[0]
}

func Defer(v byte) (r byte) {
	var buf [4]byte
	defer fill(buf[:])
	x := box{b: buf[:]}
	return x.b[0]
}

func Old() byte {
	var buf [4]byte
	var x box
	x = box{b: buf[:]}
	x.b[0] = 1
	return x.b[0]
}
