// Package trustedasmsliceshare calls functions with //lean:slice in ways that
// would give one memory two names in the model.
package trustedasmsliceshare

// two writes both.
//
//lean:trusted
//lean:slice a, b
//go:noescape
func two(a, b *byte)

// keeps has no //go:noescape line, so it can put dst in last.
//
//lean:trusted
//lean:slice dst
func keeps(dst *byte)

var last []byte

type buf struct{ b []byte }

//lean:requires 1 < len(s)
func Same(s []byte) { two(&s[0], &s[0]) }

//lean:requires 1 < len(s)
func Parts(s []byte) {
	t := s[1:]
	two(&s[0], &t[0])
}

//lean:requires b != nil && 0 < len(b.b)
func Field(b *buf) {
	s := b.b
	two(&s[0], &b.b[0])
}

//lean:requires 0 < len(s)
func Keep(s []byte) { keeps(&s[0]) }
