// Package syslogger has concurrent programs with a *log.Logger.
package syslogger

import (
	"io"
	"log"
	"os"
)

type server struct {
	logger *log.Logger
	n      int
}

func (s *server) run(done chan int) {
	s.logger.Printf("n is %d", s.n)
	done <- 1
}

func work(l *log.Logger, done chan int) {
	l.Println("work", 1, true)
	go func() {
		l.Print("in a literal")
		done <- 1
	}()
}

func maker() *log.Logger { return log.New(io.Discard, "", 0) }

//lean:system
func Run() {
	l := log.New(os.Stdout, "prefix ", log.LstdFlags)
	e := log.New(os.Stderr, "", 0)
	done := make(chan int)
	go work(l, done)
	<-done
	s := &server{logger: e, n: 2}
	go s.run(done)
	<-done
	same := l
	if same != l || l == e || l == nil {
		panic("identity")
	}
	maker().Println()
	var none *log.Logger
	if none != nil {
		none.Println("never")
	}
	byName := map[string]*log.Logger{"a": l}
	byName["a"].Print("x")
	ls := []*log.Logger{l, e}
	ls[1].Print("x")
	c := make(chan *log.Logger, 1)
	c <- e
	r := <-c
	r.Print("x")
}
