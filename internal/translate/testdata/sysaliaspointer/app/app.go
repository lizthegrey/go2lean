package app

import "example.com/sysaliaspointer/dep"

type box struct {
	p dep.P
	n int
}

// The field is a nil pointer, and not a struct in the box (issue #1552).
//
//lean:system
func Field() {
	b := &box{}
	b.n = b.p.X
}

//lean:system
func Variable() {
	var p dep.P
	p.X = 1
}

//lean:system
func Result() {
	p := get()
	p.X = 1
}

func get() dep.P { return nil }

type locked struct {
	mu dep.M
	n  int
}

//lean:system
func Lock() {
	c := &locked{}
	c.mu.Lock()
}
