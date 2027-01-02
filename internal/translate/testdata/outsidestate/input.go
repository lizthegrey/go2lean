// Package outsidestate calls methods of values that a caller gives, in functions that use the heap
// or a variable that changes (issue #1161). The state is unknown after such a call. The functions
// with a name that starts with Ok call only methods of values that the program made.
package outsidestate

import (
	"bufio"
	"errors"
	"fmt"
	"io"
	"os"
	"strings"
)

//lean:heap
type node struct{ n int }

var count int

type box struct{ e error }

type my struct{ n int }

func (my) Error() string { return "my" }

type coder interface {
	error
	Code() int
}

func Reset() { count = 0 }

func Param(e error) string { count = 1; return e.Error() }

func Node(p *node, e error) string { p.n = 1; return e.Error() }

func Field(b *box) string { count = 1; return b.e.Error() }

func Slice(es []error) (n int) {
	count = 1
	for _, e := range es {
		n += len(e.Error())
	}
	return n
}

func Map(m map[string]error) string { count = 1; return m["a"].Error() }

func Local(e error) string { count = 1; var b box; b.e = e; return b.e.Error() }

func Elem(e error) string { count = 1; es := make([]error, 1); es[0] = e; return es[0].Error() }

func Append(e error) string { count = 1; var es []error; es = append(es, e); return es[0].Error() }

func Any(x any) string {
	count = 1
	switch y := x.(type) {
	case error:
		return y.Error()
	}
	return ""
}

func Is(e error) bool { count = 1; return errors.Is(e, io.EOF) }

func As(e error) (n int) {
	count = 1
	var m my
	if errors.As(e, &m) {
		n = m.n
	}
	return n
}

func Wrap(e error) error { count = 1; return fmt.Errorf("a: %w", e) }

func Join(e error) string { count = 1; return errors.Join(e, io.EOF).Error() }

func Read(r io.Reader, b []byte) { count = 1; io.ReadFull(r, b) }

func Write(w io.Writer) { count = 1; fmt.Fprintln(w, "a") }

func text(e error) string { return e.Error() }

func same(e error) error { return e }

func Call(e error) string { count = 1; return text(e) }

func Result(e error) string { count = 1; return same(e).Error() }

//lean:trusted
func hidden(e error) string { return e.Error() }

func Hidden(e error) string { count = 1; return hidden(e) }

// Trusted has no frame in its axiom.
//
//lean:trusted
func Trusted(p *node, e error) string { p.n++; return e.Error() }

func OkNew() string { count = 1; return errors.New("a").Error() }

func OkCall() string { count = 1; return text(same(io.EOF)) }

func OkOwn(e error) string {
	count = 1
	if m, ok := e.(my); ok {
		return m.Error()
	}
	return ""
}

func OkCoder(c coder) string { count = 1; return c.Error() }

func OkCompare(e error) bool { count = 1; return e == io.EOF }

func OkScan() string {
	count = 1
	s := bufio.NewScanner(strings.NewReader("a"))
	s.Scan()
	return s.Text()
}

func OkPrint(n int) { count = 1; fmt.Fprintln(os.Stderr, n) }

func OkReplace(r *strings.Replacer) string { count = 1; return r.Replace("a") }

func OkNoState(e error) string { return e.Error() }
