package p

import (
	"context"
	"errors"
	. "net/http"
)

//lean:system
func Closed() {
	err := ErrServerClosed
	if err == nil || !errors.Is(err, ErrServerClosed) || err == context.Canceled {
		panic(err)
	}
}
