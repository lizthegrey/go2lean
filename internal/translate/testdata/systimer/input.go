// Package systimer has concurrent programs that wait for a time.
package systimer

import (
	"context"
	"time"
)

const period = 2 * time.Second

func sleeper(d time.Duration, done chan int) {
	defer time.Sleep(2 * d)
	time.Sleep(d)
	done <- 1
}

//lean:system
func Run() {
	done := make(chan int)
	go sleeper(period, done)
	select {
	case v := <-done:
		_ = v
	case <-time.After(3 * time.Second):
		<-done
	}
	<-time.After(time.Millisecond)
	time.Sleep(0)
}

// Restart waits before each new start, as Kit does, until main cancels.
func restart(ctx context.Context, done chan int) {
	for {
		select {
		case <-ctx.Done():
			done <- 1
			return
		case <-time.After(period):
		}
	}
}

//lean:system
func Restart() {
	ctx, cancel := context.WithCancel(context.Background())
	done := make(chan int)
	go restart(ctx, done)
	cancel()
	<-done
}
