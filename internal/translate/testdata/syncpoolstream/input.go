// Package syncpoolstream has no Read or Write method, so only XORKeyStream can keep a
// table that a function gives to the library.
package syncpoolstream

import (
	"bytes"
	"crypto/cipher"
	"sync"
)

var poolStream sync.Pool

// keepingStream has the slice after XORKeyStream, and a cipher.StreamReader calls that
// in Read.
type keepingStream struct{ b []byte }

func (k *keepingStream) XORKeyStream(dst, src []byte) { k.b = dst }

func readStream(k *keepingStream, r *bytes.Reader, s []byte) { cipher.StreamReader{S: k, R: r}.Read(s) }

func FillStream(k *keepingStream, r *bytes.Reader) {
	t := new([4]byte)
	readStream(k, r, t[:])
	poolStream.Put(t)
}

//lean:ensures true
func GetStream() bool {
	_, ok := poolStream.Get().(*[4]byte)
	return ok
}
