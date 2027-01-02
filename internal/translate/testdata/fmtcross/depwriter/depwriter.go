// Package depwriter has an io.Writer that writes its argument.
package depwriter

type W struct{ N int }

func (w W) Write(b []byte) (int, error) {
	clear(b)
	return len(b), nil
}
