// Package systimerreject has the uses of time that a concurrent program has no
// model for.
package systimerreject

import "time"

//lean:system
func Default() {
	done := make(chan int, 1)
	select {
	case <-done:
	case <-time.After(time.Second):
	default:
	}
}

// Channel uses the channel of time.After in another place than its receive: it
// gives one value, and not one for each receive.
//
//lean:system
func Channel() {
	c := time.After(time.Second)
	<-c
	<-c
	select {
	case <-c:
	}
	now := <-time.After(time.Second)
	_ = now
	select {
	case now := <-time.After(time.Second):
		_ = now
	}
	_ = len(time.After(time.Second))
}

type box struct{ d time.Duration }

func (b *box) next() time.Duration {
	b.d++
	return b.d
}

//lean:system
func Order() {
	b := &box{}
	time.Sleep(b.d + b.next())
}

//lean:system
func Timers() {
	t := time.NewTimer(time.Second)
	<-t.C
	t.Stop()
	t.Reset(time.Second)
	k := time.NewTicker(time.Second)
	<-k.C
	time.AfterFunc(time.Second, func() {})
	<-time.Tick(time.Second)
	go time.Sleep(time.Second)
}
