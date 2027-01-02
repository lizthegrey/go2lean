// Package sysunreached has types that only a concurrent program and code that
// nothing reachable uses name. They need no model in the sequential code.
package sysunreached

import "sync"

// job has no model in the sequential code: a channel.
type job struct{ c chan int }

// node has no model there either, as it has a job.
type node struct {
	mu sync.Mutex
	n  int
	j  job
}

func (p *node) inc() {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.n++
}

// Nothing calls blocked: it is left out, with node.
func (p *node) blocked() bool { return p.n > 1 }

var spare node

func spareN() int { return spare.n }

// point translates, so it keeps its model and the proof of sum.
type point struct{ x, y int8 }

func (p point) sum() int { return int(p.x) + int(p.y) }

//lean:system
func Run() {
	p := &node{n: 1}
	q := point{1, 2}
	done := make(chan int)
	go func() {
		p.inc()
		done <- 1
	}()
	<-done
	if q.x != 1 {
		panic("x")
	}
}

// The contract names the parameter job, not the type.
//
//lean:ensures result == job
func Same(job int) int { return job }
