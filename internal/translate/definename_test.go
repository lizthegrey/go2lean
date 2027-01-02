package translate

import (
	"strings"
	"testing"
)

// TestTrustedDefine has names that := and var define from a call with two results, where only an
// error or a reader holds the memory of b. The caller must get b back, as the body writes it.
func TestTrustedDefine(t *testing.T) {
	const q = `package q

import "io"

type My struct{ B []byte }

func (m My) Error() string { return "my" }

func Err(b []byte) (int, error) { return 1, My{b} }

type Rd struct{ B []byte }

func (r Rd) Read(p []byte) (int, error) { return 0, nil }

func Reader(b []byte) (io.Reader, int) { return Rd{b}, 1 }
`
	for _, body := range []string{
		"_, v := q.Err(b); v.(q.My).B[0] = 9",
		"var _, v = q.Err(b); v.(q.My).B[0] = 9",
		"var v error; _, v = q.Err(b); v.(q.My).B[0] = 9",
		"v, _ := q.Reader(b); v.(q.Rd).B[0] = 9",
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
