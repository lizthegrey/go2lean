// Package trustedasmslicereject has uses of //lean:slice that go2lean does not
// take.
package trustedasmslicereject

//lean:trusted
//lean:slice dst
//lean:ensures len(dst) == len(old(dst))
//go:noescape
func f(dst *byte) int

// name names no parameter, and one that is not a pointer.
//
//lean:trusted
//lean:slice n, src
//go:noescape
func name(dst *byte, n int)

// empty has no names.
//
//lean:trusted
//lean:slice
//go:noescape
func empty(dst *byte)

// body has a body.
//
//lean:trusted
//lean:slice dst
func body(dst *byte) { *dst = 0 }

// untrusted has no //lean:trusted.
//
//lean:slice dst
//go:noescape
func untrusted(dst *byte)

//lean:trusted
//lean:slice dst
//go:noescape
func size(dst *byte, n int)

// Receive receives before Go checks the index.
//
//lean:ensures true
func Receive(s []byte, c chan int) {
	size(&s[0], <-c)
	size(&s[0], func() int { return <-c }())
}

func g() int { return 0 }

//lean:ensures true
func Use(s []byte, a [4]byte, i int) int {
	var b byte
	f(&b)
	f(&s[i])
	f(&s[1])
	f(&a[0])
	f(&s[1:][0])
	n := f(&s[0]) + 1
	if i > 0 && f(&s[0]) > 0 {
		n++
	}
	t := [2]int{}
	t[g()] = f(&s[0])
	h := f
	return n + t[0] + h(&s[0])
}

// one has no //lean:slice, so its contract is about one element. Wrap has none,
// because go2lean takes the body to write all of s.
//
//lean:trusted
//go:noescape
func one(p *byte, n int)

//lean:requires 0 < len(s)
func Element(s []byte, t *[4]byte) {
	one(&s[0], len(s))
	one(&t[1], 3)
}

//lean:trusted
func Wrap(s []byte) { one(&s[0], len(s)) }

// last writes the bytes before end, which no //lean:slice names.
//
//lean:trusted
//lean:slice dst
//go:noescape
func last(dst, end *byte)

//lean:requires 1 < len(s) && 1 < len(t)
func End(s, t []byte) { last(&s[0], &t[1]) }

// Exported can have calls in other packages, which give a pointer to one byte.
//
//lean:trusted
//lean:slice dst
//go:noescape
func Exported(dst *byte)
