// Package texts has concurrent programs that build strings and errors. The end
// of the name says what the search must find. The model does not know the text,
// so it also has the runs with the other answer of each comparison: a program
// with Unknown ends in Go, and the search must say that it can panic.
package texts

import (
	"context"
	"errors"
	"fmt"
	"strings"
)

func open(name string) error {
	if name == "" {
		return fmt.Errorf("no name: %q", name)
	}
	return nil
}

// An error that the program builds is not nil, and no error is nil.
//
//lean:system
func ErrorOK() {
	if err := open(""); err == nil {
		panic("no error")
	}
	if err := open("a"); err != nil {
		panic("an error")
	}
	if err := errors.New("x"); err == nil || nil == err || errors.Is(err, nil) {
		panic("nil")
	}
}

// The text goes through a channel and a goroutine.
//
//lean:system
func SendOK() {
	ch := make(chan string, 2)
	errs := make(chan error)
	n := 3
	go func() {
		ch <- fmt.Sprintf("%d tasks", n)
		ch <- "a" + strings.Join([]string{"b", "c"}, ",")
		errs <- fmt.Errorf("task %d", n)
	}()
	if err := <-errs; err == nil {
		panic("no error")
	}
	s := <-ch
	t := <-ch
	fmt.Println(s, t)
}

// Two constants still have one answer.
//
//lean:system
func ConstantsOK() {
	a, b := "running", "failed"
	c := a
	if a == b || a != c {
		panic("the constants")
	}
	_ = fmt.Sprint(a, b)
}

// The model does not know the text, and has both answers. In Go they are equal.
//
//lean:system
func EqualUnknown() {
	n := 1
	if fmt.Sprintf("%d", n) != "1" {
		panic("not equal")
	}
}

// In Go they are not equal.
//
//lean:system
func NotEqualUnknown() {
	s := fmt.Sprint(1)
	t := s
	if t == "2" {
		panic("equal")
	}
}

// Go gives true for the wrapped error.
//
//lean:system
func WrappedUnknown() {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	err := fmt.Errorf("wait: %w", ctx.Err())
	if !errors.Is(err, context.Canceled) {
		panic("not wrapped")
	}
}

//lean:system
func PrefixUnknown() {
	if strings.HasPrefix("abc", "b") {
		panic("a prefix")
	}
}

//lean:system
func EmptyUnknown() {
	if strings.TrimSpace(" a") == "" {
		panic("empty")
	}
}

// In Go this one panics.
//
//lean:system
func TextPanic() {
	if s := "a" + fmt.Sprint(1); s == "a1" {
		panic("equal")
	}
}

type state struct{ message string }

// The arguments are read, also of a function whose result is not known.
//
//lean:system
func ArgumentRace() {
	message := "a"
	done := make(chan int, 1)
	go func() {
		message = "b"
		done <- 1
	}()
	fmt.Println(message)
	<-done
}

//lean:system
func ArgumentPanic() {
	xs := []string{"a"}
	i := 1
	_ = fmt.Sprintf("%s", xs[i])
}

// The answers end a loop in the model too.
//
//lean:system
func LoopOK() {
	s := state{message: "a"}
	n := 0
	for i := 0; i < 3; i++ {
		if strings.Contains(s.message, "a") {
			n++
		}
		s.message = s.message + "b"
	}
	if n > 3 {
		panic("too many")
	}
}

//lean:system
func WaitDeadlock() {
	ch := make(chan string)
	fmt.Println("wait")
	s := <-ch
	fmt.Println(s)
}
