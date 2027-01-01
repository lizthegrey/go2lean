// Package trustedreadkeeps has a Read that gives its argument back in an error. The model of
// r.Read(b) has an error with no memory, so it does not see that the error and b share it
// (issue #978).
package trustedreadkeeps

import "io"

type memory []byte

func (memory) Error() string { return "" }

type reader struct{}

func (reader) Read(b []byte) (int, error) { return 0, memory(b) }

//lean:trusted
func Reader() io.Reader { return reader{} }

//lean:trusted
//lean:ensures len(result) == 1
func Get(err error) []byte { return err.(memory) }

// F is false in Go, which gives 7.
//
//lean:may_panic
//lean:ensures r == 1
func F() (r byte) {
	b := []byte{1}
	_, err := Reader().Read(b)
	b[0] = 1
	m := Get(err)
	m[0] = 7
	return b[0]
}

// G is false for reader{}, which code that go2lean does not translate can give.
//
//lean:may_panic
//lean:ensures r == 1
func G(rd io.Reader) (r byte) {
	b := []byte{1}
	_, err := rd.Read(b)
	b[0] = 1
	m := Get(err)
	m[0] = 7
	return b[0]
}

//lean:may_panic
func Full(rd io.Reader, b []byte) error { _, err := io.ReadFull(rd, b); return err }

// Text is accepted: the method gets no memory that the function has.
//
//lean:may_panic
func Text(w io.Writer) error { _, err := io.WriteString(w, "a"); return err }

type counter struct{ n int }

// Write gives an error with no memory.
func (c counter) Write(b []byte) (int, error) { return len(b), io.EOF }

// Writer is accepted.
//
//lean:trusted
func Writer() io.Writer { return counter{} }
