// Package trustedhook has //lean:trusted functions that give a slice to a function of the library
// that gives it to a method of the program, which keeps it. The documentation of the library
// forbids that, and the model does not know that q.b and b share memory (issue #911).
package trustedhook

import (
	"bytes"
	"crypto/cipher"
	"encoding/json"
	"io"
)

type box struct{ b []byte }

type sink struct{ b []byte }

func (s *sink) Read(b []byte) (int, error) { s.b = b; return len(b), nil }

func (s *sink) Write(b []byte) (int, error) { s.b = b; return len(b), nil }

func (s *sink) ReadAt(b []byte, _ int64) (int, error) { s.b = b; return len(b), nil }

func (s *sink) WriteAt(b []byte, _ int64) (int, error) { s.b = b; return len(b), nil }

//lean:trusted
func Full(q *box, b []byte) { s := &sink{}; io.ReadFull(s, b); q.b = s.b }

//lean:trusted
func Offset(q *box, b []byte) { s := &sink{}; io.NewOffsetWriter(s, 0).Write(b); q.b = s.b }

//lean:trusted
func Section(q *box, b []byte) { s := &sink{}; io.NewSectionReader(s, 0, 9).Read(b); q.b = s.b }

//lean:trusted
func Limited(q *box, b []byte) { s := &sink{}; (&io.LimitedReader{R: s, N: 9}).Read(b); q.b = s.b }

//lean:trusted
func Tee(q *box, b []byte) { s := &sink{}; io.TeeReader(bytes.NewReader(nil), s).Read(b); q.b = s.b }

type text struct{ s string }

func (t *text) UnmarshalJSON(b []byte) error { t.s = string(b); return nil }

func (t *text) keep(b []byte, s *sink) { s.b = b }

// Decode is accepted.
//
//lean:trusted
func Decode(b []byte) string { t := &text{}; json.Unmarshal(b, t); return t.s }

func (s *sink) BlockSize() int { return 1 }

func (s *sink) Encrypt(_, b []byte) { s.b = b }

func (s *sink) Decrypt(_, b []byte) { s.b = b }

// Crypt has the memory in the second argument of the method.
//
//lean:trusted
func Crypt(q *box, b []byte) {
	s := &sink{}
	cipher.NewCBCDecrypter(s, []byte{1}).CryptBlocks(make([]byte, 1), b)
	q.b = s.b
}
