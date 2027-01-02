// Package sysafterfunc has concurrent programs with a timer of time.AfterFunc.
package sysafterfunc

import (
	"sync"
	"time"
)

type job struct {
	mu    sync.Mutex
	phase int // 0 is running, 1 is succeeded, 2 is stalled
}

func (j *job) stall() {
	j.mu.Lock()
	if j.phase == 0 {
		j.phase = 2
	}
	j.mu.Unlock()
}

//lean:system
func Run() {
	j := &job{}
	done := make(chan int)
	stall := time.AfterFunc(3*time.Second, func() { j.stall() })
	defer stall.Stop()
	go func() {
		stall.Reset(time.Second)
		j.mu.Lock()
		j.phase = 1
		j.mu.Unlock()
		done <- 1
	}()
	<-done
	stall.Stop()
}

type timers struct {
	t    *time.Timer
	byID map[int]*time.Timer
}

func keep(t *time.Timer) *time.Timer { return t }

//lean:system
func Places() {
	a := time.AfterFunc(0, func() {})
	s := &timers{t: a, byID: map[int]*time.Timer{1: a}}
	b := time.AfterFunc(0, func() {
		time.AfterFunc(1, func() {})
	})
	s.byID[2] = b
	s.byID[1].Reset(0)
	s.t.Stop()
	var none *time.Timer
	k := keep(a)
	if k == none || a == s.byID[2] || none != nil {
		panic("identity")
	}
	a = time.AfterFunc(0, func() {})
	a.Stop()
}
