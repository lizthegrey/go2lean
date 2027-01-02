package translate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The package a of TestImporterRegisters: F has a contract that is wrong if the code of another
// package changes n, or b.
const (
	regState = `package a

import "log"

var n byte

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	log.Print("a")
	return n
}
`
	regArg = `package a

import "log"

type T struct{ N int }

//lean:may_panic
//lean:requires len(b) == 1
//lean:ensures len(b) == 1 && b[0] == 5
func F(b []byte) { b[0] = 5; log.Print("a") }
`
	regRand = `package a

import (
	"crypto/rand"
	"io"
)

//lean:may_panic
//lean:ensures len(b) == 4
func F() (b []byte) {
	b = make([]byte, 4)
	if _, err := io.ReadFull(rand.Reader, b); err != nil {
		return make([]byte, 4)
	}
	return b
}
`
)

// TestImporterRegisters has packages that import a and register code (issue #1432). want is a part
// of the error, or "" if F is accepted.
func TestImporterRegisters(t *testing.T) {
	for _, tc := range []struct {
		name, a, want string
		files         map[string]string
	}{
		{"a method of main", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { log.SetOutput(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a variable of main", regState, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

var c int

type w struct{}

func (w) Write(b []byte) (int, error) { c++; return len(b), nil }
func init()                           { log.SetOutput(w{}) }
func main()                           { println(a.F()) }
`,
		}},
		{"os.Stdout", regState, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
	"os"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { log.SetOutput(os.Stdout) }
func main()                             { println(a.F()) }
`,
		}},
		{"a file", regState, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
	"os"
)

func main() {
	f, err := os.Create("/dev/null")
	if err != nil {
		panic(err)
	}
	log.SetOutput(f)
	println(a.F())
}
`,
		}},
		{"a file and an argument", regArg, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
	"os"
)

func main() {
	f, err := os.Create("/dev/null")
	if err != nil {
		panic(err)
	}
	log.SetOutput(f)
	a.F([]byte{1})
}
`,
		}},
		{"an argument", regArg, "writes memory that other code can have", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{ b []byte }

func (x w) Write(b []byte) (int, error) { x.b[0] = 9; return len(b), nil }
func init()                             {}
func main()                             { b := []byte{1}; log.SetOutput(w{b}); a.F(b); println(b[0]) }
`,
		}},
		{"a buffer", regArg, "writes memory that other code can have", map[string]string{
			"m": `package main

import (
	"bytes"
	"example.com/p/a"
	"log"
)

func main() { var x bytes.Buffer; log.SetOutput(&x); a.F([]byte{1}) }
`,
		}},
		{"a variable that is an argument", regArg, "writes memory that other code can have", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

var g = []byte{1}

type w struct{}

func (w) Write(b []byte) (int, error) { g[0] = 9; return len(b), nil }
func main()                           { log.SetOutput(w{}); a.F(g); println(g[0]) }
`,
		}},
		{"a helper that registers", regState, "changes a package-level variable or the heap", map[string]string{
			"h": `package h

import (
	"io"
	"log"
)

func Set(w io.Writer) { log.SetOutput(w) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { h.Set(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"slog", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log/slog"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                           { slog.SetDefault(slog.New(slog.NewTextHandler(w{}, nil))) }
func main()                           { println(a.F()) }
`,
		}},
		{"a package that main imports", regState, "changes a package-level variable or the heap", map[string]string{
			"b": `package b

import (
	"example.com/p/a"
	"log"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func Init()                           { log.SetOutput(w{}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/b"
)

func main() { b.Init(); println(a.F()) }
`,
		}},
		{"nothing registered", regState, "", map[string]string{
			"m": `package main

import "example.com/p/a"

func main() { println(a.F()) }
`,
		}},
		{"a package of no program with a", regState, "", map[string]string{
			"x": `package x

import "log"

type w struct{ b []byte }

func (x w) Write(b []byte) (int, error) { x.b[0] = 1; return len(b), nil }
func Init(b []byte)                     { log.SetOutput(w{b}) }
`,
			"m": `package main

import "example.com/p/a"

func main() { println(a.F()) }
`,
		}},
		{"a package that does not compile", regState, "go2lean cannot read this package", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

func main() { log.SetOutput(undefined); println(a.F()) }
`,
		}},
		{"a package for another system", regState, "", map[string]string{
			"m": `//go:build windows

package main

import (
	"example.com/p/a"
	"log"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func main()                           { log.SetOutput(w{}); println(a.F()) }
`,
		}},
		{"the state of a package that a imports", `package a

import "example.com/p/d"

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) { return d.F() }
`, "changes a package-level variable or the heap", map[string]string{
			"d": `package d

import "log"

var n byte

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	log.Print("a")
	return n
}
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/d"
	"log"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { d.Bump(); return len(b), nil }
func init()                             { log.SetOutput(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"the state of a package that a imports, in another program", `package a

import "example.com/p/d"

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) { return d.F() }
`, "", map[string]string{
			"d": `package d

import "log"

var n byte

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	log.Print("a")
	return n
}
`,
			"m": `package main

import (
	"example.com/p/d"
	"log"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { d.Bump(); return len(b), nil }
func init()                             { log.SetOutput(w{}) }
func main()                             { println(d.F()) }
`,
		}},
		{"a function value", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{ f func() }

func (x w) Write(b []byte) (int, error) { x.f(); return len(b), nil }
func main()                             { log.SetOutput(w{a.Bump}); println(a.F()) }
`,
		}},
		{"a method of a logger", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { log.Default().SetOutput(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a writer that reads the state", regState, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { _ = a.Get(); return len(b), nil }
func init()                             { log.SetOutput(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a setter of a", `package a

import (
	"io"
	"log"
)

var n byte

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	log.Print("a")
	return n
}
func SetLog(w io.Writer) { log.SetOutput(w) }
`, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { a.SetLog(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a setter of a and os.Stdout", `package a

import (
	"io"
	"log"
)

var n byte

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	log.Print("a")
	return n
}
func SetLog(w io.Writer) { log.SetOutput(w) }
`, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"os"
)

func main() { a.SetLog(os.Stdout); println(a.F()) }
`,
		}},
		{"flag.Func", `package a

import "flag"

var n byte

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	flag.Parse()
	return n
}
`, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"flag"
	"os"
)

func main() {
	flag.Func("x", "", func(string) error { a.Bump(); return nil })
	os.Args = []string{"m", "-x", "1"}
	println(a.F())
}
`,
		}},
		{"rand.Reader", `package a

import "crypto/rand"

//lean:may_panic
//lean:ensures len(b) == 4
func F() (b []byte) {
	b = make([]byte, 4)
	if _, err := rand.Read(b); err != nil {
		return make([]byte, 4)
	}
	return b
}
`, "can panic, and the model", map[string]string{
			"m": `package main

import (
	"crypto/rand"
	"example.com/p/a"
)

type r struct{}

func (r) Read(b []byte) (int, error) { panic("x") }
func main()                          { rand.Reader = r{}; a.F() }
`,
		}},
		{"a range over rand.Reader", regRand, "can panic, and the model", map[string]string{
			"m": `package main

import (
	"crypto/rand"
	"example.com/p/a"
	"io"
)

type r struct{}

func (r) Read(b []byte) (int, error) { panic("x") }
func main() {
	for _, rand.Reader = range []io.Reader{r{}} {
	}
	a.F()
}
`,
		}},
		{"the address of rand.Reader", regRand, "can panic, and the model", map[string]string{
			"h": `package h

import (
	"crypto/rand"
	"io"
)

func P() *io.Reader { return &(rand.Reader) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

type r struct{}

func (r) Read(b []byte) (int, error) { panic("x") }
func main()                          { *h.P() = r{}; a.F() }
`,
		}},
		// A read registers nothing, so go2lean does not look at the package (issue #1698).
		{"a read of rand.Reader", regRand, "", map[string]string{
			"m": `package main

import (
	"crypto/rand"
	"example.com/p/a"
	"io"
)

type t struct{ r io.Reader }

func main() { _ = &t{rand.Reader}; undefined(); a.F() }
`,
		}},
		{"expvar", `package a

import "expvar"

var n int

func Bump() { n++ }

//lean:trusted
//lean:ensures true
func show() { _ = expvar.Get("x").String() }

//lean:ensures r == 0
func F() (r int) { n = 0; show(); return n }
`, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"expvar"
)

func main() { expvar.Publish("x", expvar.Func(func() any { a.Bump(); return 1 })); println(a.F()) }
`,
		}},
		{"a type of a package with no model", regState, "changes a package-level variable or the heap", map[string]string{
			"b": `package b

import "example.com/p/a"

type W struct{}

func (W) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }

//lean:ensures true
func Bad(c chan int) int {
	select {
	case x := <-c:
		return x
	default:
		return 0
	}
}
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/b"
	"log"
)

func main() { log.SetOutput(b.W{}); println(a.F()) }
`,
		}},
		{"a function value that registers", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { f := log.SetOutput; f(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a logger of another package", regState, "changes a package-level variable or the heap", map[string]string{
			"c": `package c

import "log"

var L = log.Default()
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/c"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { c.L.SetOutput(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a logger in an interface", regState, "changes a package-level variable or the heap", map[string]string{
			"c": `package c

import (
	"io"
	"log"
)

type S interface{ SetOutput(io.Writer) }

func L() S { return log.Default() }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/c"
)

type w struct{}

func (x w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func init()                             { c.L().SetOutput(w{}) }
func main()                             { println(a.F()) }
`,
		}},
		{"a type of a third package", regState, "changes a package-level variable or the heap", map[string]string{
			"b": `package b

import "example.com/p/a"

type W struct{}

func (W) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/b"
	"log"
)

func main() { log.SetOutput(b.W{}); println(a.F()) }
`,
		}},
		{"memory that a does not get", regArg, "", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	"log"
)

type w struct{ t *a.T }

func (x w) Write(b []byte) (int, error) { x.t.N++; return len(b), nil }
func main()                             { log.SetOutput(w{&a.T{}}); a.F([]byte{1}) }
`,
		}},
		{"an import with a name", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	l "log"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func main()                           { l.SetOutput(w{}); println(a.F()) }
`,
		}},
		{"an import with a dot", regState, "changes a package-level variable or the heap", map[string]string{
			"m": `package main

import (
	"example.com/p/a"
	. "log"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func main()                           { SetOutput(w{}); println(a.F()) }
`,
		}},
		{"a variable of another package that main fills", regState, "changes a package-level variable or the heap", map[string]string{
			"h": `package h

import (
	"io"
	"log"
)

var Out io.Writer = io.Discard

type w struct{}

func (w) Write(b []byte) (int, error) { Out.Write(b); return len(b), nil }
func init()                           { log.SetOutput(w{}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func (w) Do()                         { a.Bump() }
func init()                           { h.Out = w{} }
func main()                           { println(a.F()) }
`,
		}},
		{"the same with os.Stdout", regState, "", map[string]string{
			"h": `package h

import (
	"io"
	"log"
)

var Out io.Writer = io.Discard

type w struct{}

func (w) Write(b []byte) (int, error) { Out.Write(b); return len(b), nil }
func init()                           { log.SetOutput(w{}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
	"os"
)

func main() { h.Out = os.Stdout; println(a.F()) }
`,
		}},
		{"the same with an interface of the program", regState, "changes a package-level variable or the heap", map[string]string{
			"h": `package h

import "log"

type B interface{ Do() }

var X B

type w struct{}

func (w) Write(b []byte) (int, error) {
	if X != nil {
		X.Do()
	}
	return len(b), nil
}
func init() { log.SetOutput(w{}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func (w) Do()                         { a.Bump() }
func init()                           { h.X = w{} }
func main()                           { println(a.F()) }
`,
		}},
		{"the same with a writer that changes a variable of its own too", regState, "changes a package-level variable or the heap", map[string]string{
			"h": `package h

import (
	"io"
	"log"
)

var N int
var Out io.Writer = io.Discard

type w struct{}

func (w) Write(b []byte) (int, error) { N++; Out.Write(b); return len(b), nil }
func init()                           { log.SetOutput(w{}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func (w) Do()                         { a.Bump() }
func init()                           { h.Out = w{} }
func main()                           { println(a.F()) }
`,
		}},
		{"a setter of another package with such a writer", regState, "changes a package-level variable or the heap", map[string]string{
			"h": `package h

import (
	"io"
	"log"
)

var N int

type c struct{ w io.Writer }

func (x c) Write(b []byte) (int, error) { N++; return x.w.Write(b) }
func Set(w io.Writer)                   { log.SetOutput(c{w}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func (w) Do()                         { a.Bump() }
func init()                           { h.Set(w{}) }
func main()                           { println(a.F()) }
`,
		}},
		{"a list of another package", regState, "changes a package-level variable or the heap", map[string]string{
			"h": `package h

import "log"

type B interface{ Do() }

var xs []B

func Add(b B) { xs = append(xs, b) }

type w struct{}

func (w) Write(b []byte) (int, error) {
	for _, x := range xs {
		x.Do()
	}
	return len(b), nil
}
func init() { log.SetOutput(w{}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func (w) Do()                         { a.Bump() }
func init()                           { h.Add(w{}) }
func main()                           { println(a.F()) }
`,
		}},
		{"an any of another package", regState, "changes a package-level variable or the heap", map[string]string{
			"h": `package h

import "log"

var X any

type w struct{}

func (w) Write(b []byte) (int, error) {
	if x, ok := X.(interface{ Do() }); ok {
		x.Do()
	}
	return len(b), nil
}
func init() { log.SetOutput(w{}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func (w) Do()                         { a.Bump() }
func init()                           { h.X = w{} }
func main()                           { println(a.F()) }
`,
		}},
		{"a slice of another package", regArg, "writes memory that other code can have", map[string]string{
			"h": `package h

import "log"

var G []byte

type w struct{}

func (w) Write(b []byte) (int, error) {
	if G != nil {
		G[0] = 9
	}
	return len(b), nil
}
func init() { log.SetOutput(w{}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

func init() {}
func main() { b := []byte{1}; h.G = b; a.F(b); println(b[0]) }
`,
		}},
		{"a function variable of another package", regState, "changes a package-level variable or the heap", map[string]string{
			"h": `package h

import "log"

var Hook = func() {}

type w struct{}

func (w) Write(b []byte) (int, error) { Hook(); return len(b), nil }
func init()                           { log.SetOutput(w{}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

func init() { h.Hook = a.Bump }
func main() { println(a.F()) }
`,
		}},
		{"a value of a third package", regState, "changes a package-level variable or the heap", map[string]string{
			"h": `package h

import (
	"io"
	"log"
)

var Out io.Writer = io.Discard

type w struct{}

func (w) Write(b []byte) (int, error) { Out.Write(b); return len(b), nil }
func init()                           { log.SetOutput(w{}) }
`,
			"z": `package z

import "example.com/p/a"

type W struct{}

func (W) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
	"example.com/p/z"
)

func main() { h.Out = z.W{}; println(a.F()) }
`,
		}},
		{"a package between", regState, "changes a package-level variable or the heap", map[string]string{
			"h": `package h

import (
	"io"
	"log"
)

var Out io.Writer = io.Discard

type w struct{}

func (w) Write(b []byte) (int, error) { Out.Write(b); return len(b), nil }
func init()                           { log.SetOutput(w{}) }
`,
			"k": `package k

import (
	"example.com/p/h"
	"io"
)

func Set(w io.Writer) { h.Out = w }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/k"
)

type w struct{}

func (w) Write(b []byte) (int, error) { a.Bump(); return len(b), nil }
func main()                           { k.Set(w{}); println(a.F()) }
`,
		}},
		{"a fills the variable", `package a

import (
	"example.com/p/h"
	"log"
)

var n byte

type W struct{}

func (W) Write(b []byte) (int, error) { n++; return len(b), nil }

func init() { h.Out = W{} }

func Bump() { n++ }

func Get() byte { return n }

//lean:may_panic
//lean:ensures r == 0
func F() (r byte) {
	n = 0
	log.Print("a")
	return n
}
`, "changes a package-level variable or the heap", map[string]string{
			"h": `package h

import (
	"io"
	"log"
)

var Out io.Writer = io.Discard

type w struct{}

func (w) Write(b []byte) (int, error) { Out.Write(b); return len(b), nil }
func init()                           { log.SetOutput(w{}) }
`,
			"m": `package main

import "example.com/p/a"

func main() { println(a.F()) }
`,
		}},
		{"a writer that changes only its own package", regState, "", map[string]string{
			"h": `package h

import "log"

var N int

type w struct{}

func (w) Write(b []byte) (int, error) { N++; return len(b), nil }
func init()                           { log.SetOutput(w{}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

var _ = h.N

func init() {}
func main() { println(a.F()) }
`,
		}},
		{"a value for another package that writes an argument", regArg, "writes memory that other code can have", map[string]string{
			"h": `package h

import (
	"io"
	"log"
)

var Out io.Writer = io.Discard

type w struct{}

func (w) Write(b []byte) (int, error) { Out.Write(b); return len(b), nil }
func init()                           { log.SetOutput(w{}) }
`,
			"m": `package main

import (
	"example.com/p/a"
	"example.com/p/h"
)

type w struct{ b []byte }

func (x w) Write(b []byte) (int, error) { x.b[0] = 9; return len(b), nil }
func main()                             { b := []byte{1}; h.Out = w{b}; a.F(b); println(b[0]) }
`,
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			write := func(name, src string) {
				p := filepath.Join(dir, filepath.FromSlash(name))
				if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(p, []byte(src), 0o600); err != nil {
					t.Fatal(err)
				}
			}
			write("go.mod", "module example.com/p\n\ngo 1.24\n")
			write("a/a.go", tc.a)
			write("a/a_test.go", "package a\n\nimport (\n\t\"log\"\n\t\"testing\"\n)\n\ntype w struct{}\n\nfunc (w) Write(b []byte) (int, error) { panic(1) }\n\nfunc TestF(t *testing.T) { log.SetOutput(w{}) }\n")
			for p, src := range tc.files {
				write(p+"/f.go", src)
			}
			for _, s := range []*Session{nil, NewSession()} {
				_, err := Dir(filepath.Join(dir, "a"), Options{Session: s})
				if tc.want == "" && err != nil || tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want)) {
					t.Errorf("error %v, want %q", err, tc.want)
				}
			}
		})
	}
}
