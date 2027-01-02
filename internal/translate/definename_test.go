package translate

import (
	"strings"
	"testing"
)

// TestTrustedDefine has calls with two results, where only an error or a reader holds the memory of
// b: into names that := and var define (issue #2011), into a variable of another type, and from a
// generic function (issue #2013). The caller must get b back, as the body writes it.
func TestTrustedDefine(t *testing.T) {
	const q = `package q

import "io"

type My struct{ B []byte }

func (m My) Error() string { return "my" }

func Err(b []byte) (int, error) { return 1, My{b} }

type Rd struct{ B []byte }

func (r Rd) Read(p []byte) (int, error) { return 0, nil }

func Reader(b []byte) (io.Reader, int) { return Rd{b}, 1 }

func Two[T any](x T) ([]byte, T) { return nil, x }

func Gives(b []byte) ([]byte, error) { return Two[error](My{b}) }

func Defines(b []byte) { _, v := Two[error](My{b}); v.(My).B[0] = 9 }

func Assigns(b []byte) { var v error; _, v = Two(error(My{b})); v.(My).B[0] = 9 }
`
	for _, body := range []string{
		"_, v := q.Err(b); v.(q.My).B[0] = 9",
		"var _, v = q.Err(b); v.(q.My).B[0] = 9",
		"var v error; _, v = q.Err(b); v.(q.My).B[0] = 9",
		"v, _ := q.Reader(b); v.(q.Rd).B[0] = 9",
		"var v any; _, v = q.Err(b); v.(q.My).B[0] = 9",
		"_, v := q.Gives(b); v.(q.My).B[0] = 9",
		"q.Defines(b)",
		"q.Assigns(b)",
	} {
		res, err := Dir(writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "q/q.go": q,
			"p.go": "package p\n\nimport \"m/q\"\n\n//lean:trusted\n//lean:may_panic\nfunc T(b []byte) { " + body + " }\n"}), Options{})
		if err != nil {
			t.Errorf("%s: %v", body, err)
		} else if !strings.Contains(res.Gen, "opaque T (b : (Slice UInt8)) : GoM (Slice UInt8)") {
			t.Errorf("%s: the caller does not get b back", body)
		}
	}
}
