// Package acquireslog has a handler that waits for another goroutine (issue #1640).
package acquireslog

import (
	"context"
	"log"
	"log/slog"
)

var c = make(chan int)

type handler struct{}

func (handler) Enabled(context.Context, slog.Level) bool  { return true }
func (handler) Handle(context.Context, slog.Record) error { <-c; return nil }
func (h handler) WithAttrs([]slog.Attr) slog.Handler      { return h }
func (h handler) WithGroup(string) slog.Handler           { return h }

func init() { slog.SetDefault(slog.New(handler{})) }

// G is shared.
type G struct{ N int }

//lean:may_panic
//lean:requires g != nil
//lean:ensures r
func Same(g *G) (r bool) {
	x := g.N
	log.Print("a")
	return x == g.N
}
