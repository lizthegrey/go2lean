// Package readresults has a Read that gets a part of its argument and an error from one call, and
// gives only the error back. The error does not hold the memory of the argument, also if := defines
// its name, so the calls that can run Read are accepted (see issue #978).
package readresults

import (
	"errors"
	"fmt"
	"io"
)

var errShort = errors.New("short")

func decode(dst []byte) ([]byte, error) {
	if len(dst) < 4 {
		return nil, errShort
	}
	return dst[:4], nil
}

type Reader struct{ n int }

func (r *Reader) Read(buf []byte) (int, error) {
	dst, err := decode(buf)
	return len(dst), err
}

// Fill can call Reader.Read.
func Fill(src io.Reader, dst []byte) (int, error) { return src.Read(dst) }

// Next gives Errorf an error and a value next to it.
func Next(n int, err error) error { return fmt.Errorf("%d: %w", n, err) }
