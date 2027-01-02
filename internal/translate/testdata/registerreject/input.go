// Package registerreject registers code in the standard library that changes the state
// (issue #1399). go2lean leaves init out of the model.
package registerreject

import (
	"crypto/rand"
	"flag"
	"io"
	"log"
)

var N byte

type counter struct{}

func (counter) Write(b []byte) (int, error) { N++; return len(b), nil }

func (counter) Read(b []byte) (int, error) { N++; return len(b), nil }

type value struct{}

func (value) String() string { return "" }

func (value) Set(string) error { N++; return nil }

func init() {
	log.SetOutput(io.MultiWriter(io.Discard, counter{}))
	flag.Var(value{}, "v", "")
	rand.Reader = counter{}
}

// Log gives 1 in Go.
//
//lean:may_panic
//lean:ensures r == 0
func Log() (r byte) {
	N = 0
	log.Print("a")
	return N
}

// Helper calls it in another function.
//
//lean:may_panic
//lean:ensures r == 0
func Helper() (r byte) {
	N = 0
	write()
	return N
}

func write() { log.Println("a") }

//lean:may_panic
//lean:ensures r == 0
func Flags() (r byte) {
	N = 0
	flag.Parse()
	return N
}

//lean:may_panic
//lean:ensures r == 0
func Random() (r byte) {
	N = 0
	b := make([]byte, 4)
	io.ReadFull(rand.Reader, b)
	return N
}

// Quiet calls none of them.
//
//lean:ensures r == 1
func Quiet() (r byte) {
	N = 1
	return N
}
