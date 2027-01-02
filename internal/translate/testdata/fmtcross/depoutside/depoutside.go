// Package depoutside has functions that call a method of their argument (issue #1161).
package depoutside

// Text calls it.
func Text(e error) string { return e.Error() }

// Same gives it back.
func Same(e error) error { return e }

// Texter is an interface that Box has.
type Texter interface{ Text() string }

// Box has an error.
type Box struct{ E error }

// Text calls it.
func (b Box) Text() string {
	if b.E == nil {
		return ""
	}
	return b.E.Error()
}

// Make puts it in a Box.
func Make(e error) Texter { return Box{e} }

// Len calls nothing of it.
func Len(es []error) int { return len(es) }

// Show calls Text through the interface, so the model has the method (issue #1856).
func Show(t Texter) string { return t.Text() }
