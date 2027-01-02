package translate

import (
	"bufio"
	"context"
	"encoding/hex"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"maps"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"strconv"
	"strings"
	"testing"
)

// goSentinels are the values of stdSentinels in the Go of the test.
var goSentinels = map[string]error{
	"strconv.ErrSyntax":      strconv.ErrSyntax,
	"strconv.ErrRange":       strconv.ErrRange,
	"io.EOF":                 io.EOF,
	"io.ErrUnexpectedEOF":    io.ErrUnexpectedEOF,
	"io.ErrShortWrite":       io.ErrShortWrite,
	"io.ErrShortBuffer":      io.ErrShortBuffer,
	"io.ErrNoProgress":       io.ErrNoProgress,
	"io.ErrClosedPipe":       io.ErrClosedPipe,
	"io/fs.ErrInvalid":       fs.ErrInvalid,
	"io/fs.ErrPermission":    fs.ErrPermission,
	"io/fs.ErrExist":         fs.ErrExist,
	"io/fs.ErrNotExist":      fs.ErrNotExist,
	"io/fs.ErrClosed":        fs.ErrClosed,
	"os.ErrInvalid":          os.ErrInvalid,
	"os.ErrPermission":       os.ErrPermission,
	"os.ErrExist":            os.ErrExist,
	"os.ErrNotExist":         os.ErrNotExist,
	"os.ErrClosed":           os.ErrClosed,
	"encoding/hex.ErrLength": hex.ErrLength,
	"flag.ErrHelp":           flag.ErrHelp,
	"bufio.ErrTooLong":       bufio.ErrTooLong,

	"context.Canceled":            context.Canceled,
	"context.DeadlineExceeded":    context.DeadlineExceeded,
	"net/http.ErrServerClosed":    http.ErrServerClosed,
	"path/filepath.ErrBadPattern": filepath.ErrBadPattern,
}

// TestStdSentinels checks the sentinels of the standard library against Go
// and against the Lean models: the same text, the same identity for
// os.ErrNotExist and fs.ErrNotExist (they are one variable), and a Lean
// definition with the identity and the text.
func TestStdSentinels(t *testing.T) {
	var lean strings.Builder
	for _, f := range []string{"Errors.lean", "Strings.lean", "Hex.lean", "Scanner.lean", "FilepathMatch.lean"} {
		b, err := os.ReadFile(filepath.Join("..", "..", "lean", "Go2Lean", f))
		if err != nil {
			t.Fatal(err)
		}
		lean.Write(b)
	}
	src := lean.String()
	if len(goSentinels) != len(stdSentinels) {
		t.Errorf("goSentinels has %d entries and stdSentinels %d", len(goSentinels), len(stdSentinels))
	}
	for key, ss := range stdSentinels {
		g, ok := goSentinels[key]
		if !ok {
			t.Errorf("%s: not in goSentinels", key)
			continue
		}
		// os.ErrNotExist and the like are the variables of io/fs.
		if strings.HasPrefix(key, "os.") {
			if g != goSentinels["io/fs."+strings.TrimPrefix(key, "os.")] {
				t.Errorf("%s is not the variable of io/fs, so it needs its own identity", key)
			}
			if ss.id != "io/fs."+strings.TrimPrefix(key, "os.") {
				t.Errorf("%s has the identity %s", key, ss.id)
			}
		} else if ss.id != key {
			t.Errorf("%s has the identity %s", key, ss.id)
		}
		re := regexp.MustCompile(`errorsSentinel "` + regexp.QuoteMeta(ss.id) + `"\s+\(GoString.ofString "([^"]*)"\)`)
		m := re.FindStringSubmatch(src)
		if m == nil {
			t.Errorf("%s: no Lean definition with the identity %q", key, ss.id)
			continue
		}
		if m[1] != g.Error() {
			t.Errorf("%s: Lean text %q, Go text %q", key, m[1], g.Error())
		}
		name := ss.lean[strings.LastIndex(ss.lean, ".")+1:]
		if !strings.Contains(src, "def "+name+" ") && !strings.Contains(src, "def "+name+"\n") {
			t.Errorf("%s: no Lean definition %s", key, ss.lean)
		}
	}
}

// TestExitError checks the facts of Go that the model of *exec.ExitError has:
// the text and the code are those of the *os.ProcessState in it, also if that
// is nil, and errors.Unwrap gives nil.
func TestExitError(t *testing.T) {
	for script, want := range map[string]struct {
		code int
		text string
	}{"exit 3": {3, "exit status 3"}, "kill -9 $$": {-1, "signal: killed"}} {
		err := exec.Command("sh", "-c", script).Run()
		var e *exec.ExitError
		if !errors.As(fmt.Errorf("run: %w", err), &e) {
			t.Fatalf("%s: %v (%T) is not an *exec.ExitError", script, err, err)
		}
		if e.ExitCode() != want.code || e.Error() != want.text || errors.Unwrap(e) != nil {
			t.Errorf("%s: code %d, text %q, unwrap %v", script, e.ExitCode(), e.Error(), errors.Unwrap(e))
		}
	}
	zero := &exec.ExitError{}
	if zero.ExitCode() != -1 || zero.Error() != "<nil>" {
		t.Errorf("the zero value: code %d, text %q", zero.ExitCode(), zero.Error())
	}
}

// TestExitErrorMethods checks exitErrorMethods against the method set of
// *exec.ExitError.
func TestExitErrorMethods(t *testing.T) {
	got := map[string]string{}
	ty := reflect.TypeOf(&exec.ExitError{})
	for i := 0; i < ty.NumMethod(); i++ {
		m := ty.Method(i)
		s := "func()"
		if m.Type.NumIn() != 1 || m.Type.NumOut() != 1 {
			t.Fatalf("%s has the type %s", m.Name, m.Type)
		}
		got[m.Name] = s + " " + strings.ReplaceAll(m.Type.Out(0).String(), "interface {}", "any")
	}
	if !maps.Equal(got, exitErrorMethods) {
		t.Errorf("the methods of *exec.ExitError are %v, and exitErrorMethods is %v", got, exitErrorMethods)
	}
}

// TestNumErrorText checks the model of the text of a *strconv.NumError
// against Go: "strconv." + Func + ": parsing " + Quote(Num) + ": " + Err.
func TestNumErrorText(t *testing.T) {
	_, err := strconv.Atoi("x")
	ne, ok := err.(*strconv.NumError)
	if !ok {
		t.Fatalf("Atoi gives %T", err)
	}
	if ne.Func != "Atoi" || ne.Num != "x" || ne.Err != strconv.ErrSyntax {
		t.Errorf("fields: %q %q %v", ne.Func, ne.Num, ne.Err)
	}
	if want := "strconv." + ne.Func + ": parsing " + strconv.Quote(ne.Num) + ": " + ne.Err.Error(); ne.Error() != want {
		t.Errorf("Error() = %q, want %q", ne.Error(), want)
	}
	if ne.Unwrap() != ne.Err {
		t.Error("Unwrap is not the field Err")
	}
}
