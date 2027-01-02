// Package sysloggerreject has the uses of a *log.Logger that a concurrent program
// has no model for.
package sysloggerreject

import (
	"bytes"
	"io"
	"log"
	"os"
	"sync"
)

type locked struct{ mu sync.Mutex }

func (w *locked) Write(p []byte) (int, error) {
	w.mu.Lock()
	return len(p), nil
}

type named int

func (named) String() string { panic("String") }

type embeds struct{ *log.Logger }

var global = log.New(os.Stdout, "", 0)

func give(w io.Writer) { log.New(w, "", 0).Print("x") }

func file() *os.File { return os.Stdout }

//lean:system
func Writers() {
	log.New(&locked{}, "", 0).Print("x")
	give(os.Stdout)
	log.New(io.MultiWriter(os.Stdout), "", 0).Print("x")
	log.New(&bytes.Buffer{}, "", 0).Print("x")
	log.New(nil, "", 0).Print("x")
	log.New(file(), "", 0).Print("x")
	log.New(log.Writer(), "", 0).Print("x")
}

//lean:system
func Methods() {
	l := log.New(os.Stdout, "", 0)
	l.SetOutput(&locked{})
	l.SetPrefix("x")
	l.SetFlags(0)
	_ = l.Writer()
	_ = l.Output(1, "x")
	l.Fatal("x")
	l.Panicln("x")
	f := l.Println
	f("x")
	(*log.Logger).Println(l, "x")
}

//lean:system
func Arguments() {
	l := log.New(os.Stdout, "", 0)
	l.Print(named(1))
	l.Print([]any{1}...)
	l.Print(l)
	l.Print([]int{1})
}

//lean:system
func Values() {
	a := &log.Logger{}
	a.Print("x")
	b := new(log.Logger)
	b.Print("x")
	var c log.Logger
	c.Print("x")
	l := log.New(os.Stdout, "", 0)
	d := *l
	d.Print("x")
	p := &l
	(*p).Print("x")
	global.Print("x")
	e := embeds{l}
	e.Print("x")
	var x any = l
	_ = x
}

type holder struct {
	l *log.Logger
	n int
}

func (h *holder) clear() int {
	h.l = nil
	return 1
}

func (h *holder) fill() int {
	h.l = log.New(io.Discard, "", 0)
	return 1
}

// Order has calls whose arguments change the logger: Go can read it before or
// after them.
//
//lean:system
func Order() {
	h := &holder{l: log.New(io.Discard, "", 0)}
	h.l.Print(h.clear())
	h.l.Printf("%d", h.fill())
	m := map[int]*holder{1: h}
	m[1].l.Println(h.clear())
}
