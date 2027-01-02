// Package logger has concurrent programs with a *log.Logger (#928). The end of a
// name is what the program does.
package logger

import (
	"io"
	"log"
	"os"
)

func want(ok bool) {
	if !ok {
		panic("want")
	}
}

type server struct {
	logger *log.Logger
	n      int
}

func work(l *log.Logger, done chan int) {
	l.Println("work", 1, true)
	l.Print()
	done <- 1
}

//lean:system
func ShareOK() {
	l := log.New(io.Discard, "x ", log.LstdFlags)
	done := make(chan int)
	go work(l, done)
	go func() {
		l.Printf("%d", 1)
		done <- 1
	}()
	<-done
	<-done
}

func fresh() *log.Logger { return log.New(os.Stderr, "", 0) }

//lean:system
func IdentityOK() {
	l, e := fresh(), fresh()
	same := l
	want(same == l && l != e && l != nil)
	byLogger := []*log.Logger{l, e}
	byLogger[0], byLogger[1] = byLogger[1], byLogger[0]
	want(byLogger[0] == e && byLogger[1] == l)
	var none *log.Logger
	want(none == nil && none != l)
	p := &l
	*p = e
	want(l == e && same != e)
	(*p).Print()
}

//lean:system
func LoopOK() {
	var last *log.Logger
	for i := 0; i < 3; i++ {
		l := log.New(io.Discard, "", 0)
		want(l != last)
		last = l
	}
	last.Println("last")
}

//lean:system
func NilPanic() {
	var l *log.Logger
	l.Println("x")
}

//lean:system
func NilFieldPanic() {
	s := &server{n: 1}
	s.logger.Println("x")
}

//lean:system
func MissingPanic() {
	m := map[string]*log.Logger{"a": log.New(io.Discard, "", 0)}
	m["a"].Println("x")
	m["b"].Println("x")
}

//lean:system
func ClosedPanic() {
	c := make(chan *log.Logger)
	close(c)
	l := <-c
	l.Print("x")
}

func wait(c chan int) int {
	v := <-c
	return v
}

// Go computes the arguments first, so the program waits and does not panic.
//
//lean:system
func ArgumentsDeadlock() {
	var l *log.Logger
	c := make(chan int)
	l.Println(wait(c))
}

//lean:system
func FieldRace() {
	s := &server{logger: log.New(io.Discard, "", 0)}
	done := make(chan int)
	go func() {
		s.logger.Println("x")
		done <- 1
	}()
	s.logger = log.New(io.Discard, "", 0)
	<-done
}

//lean:system
func ArgumentRace() {
	l := log.New(io.Discard, "", 0)
	s := &server{logger: l}
	done := make(chan int)
	go func() {
		l.Println(s.n)
		done <- 1
	}()
	s.n = 1
	<-done
}

//lean:system
func FieldOK() {
	s := &server{logger: log.New(io.Discard, "", 0), n: 2}
	done := make(chan int)
	go func() {
		s.logger.Println(s.n)
		done <- 1
	}()
	s.logger.Println(s.n)
	<-done
}

func (s *server) get() *log.Logger { return s.logger }

func (s *server) clear() int {
	s.logger = nil
	return 1
}

// GetThenClear: Go calls get before clear, so the logger is not nil.
//
//lean:system
func GetThenClear() {
	s := &server{logger: log.New(io.Discard, "", 0)}
	s.get().Print(s.clear())
}
