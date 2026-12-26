// Package syscontextalias has a context with another name of another package, and does
// not import context.
package syscontextalias

import (
	"time"

	"github.com/kitproj/go2lean/internal/translate/testdata/syscontexttypes/lib"
)

type aliasCtx int

func (aliasCtx) Deadline() (t time.Time, ok bool) { return }
func (aliasCtx) Done() <-chan struct{}            { return nil }
func (aliasCtx) Err() error                       { return nil }
func (aliasCtx) Value(any) any                    { return nil }

//lean:system
func Alias() {
	var c lib.C = aliasCtx(0)
	if c != nil {
		panic("not nil")
	}
}
