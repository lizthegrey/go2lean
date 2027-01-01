package keyerror

import (
	"errors"
	"fmt"
	"strings"
)

type graph struct{ Children map[string][]string }

//lean:system
func QueueOK() {
	d := &graph{Children: map[string][]string{"a": {"b", "c"}}}
	events := make(chan string, 2)
	queue := func() {
		for _, child := range d.Children["a"] {
			events <- child
		}
	}
	if _, ok := d.Children["missing"]; !ok {
		err := fmt.Errorf("missing %q", "missing")
		if err == nil {
			panic(1)
		}
		queue()
	}
	first := <-events
	second := <-events
	if first != "b" || second != "c" {
		panic(2)
	}
}

//lean:system
func PredicateOK() {
	m := map[string]int{"a": 1}
	if strings.Contains("abc", "b") {
		m["a"]++
	}
	if m["a"] == 0 {
		panic(1)
	}
}

//lean:system
func ChildRace() {
	if errors.New("failure") == nil {
		panic(1)
	}
	d := &graph{Children: map[string][]string{"a": {"b", "c"}}}
	start, done := make(chan int), make(chan int)
	go func() { <-start; d.Children["a"][1] = "x"; done <- 1 }()
	for i, child := range d.Children["a"] {
		if i == 0 {
			start <- 1
		}
		if child == "" {
			panic(2)
		}
	}
	<-done
}
