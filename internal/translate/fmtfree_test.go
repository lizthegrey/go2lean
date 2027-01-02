package translate

import (
	"strings"
	"testing"
)

const freeFormatHeader = `package p

import (
	"fmt"
	"io"
	"path"
	"runtime"
	"strconv"
)

var _ = io.WriteString
var _ = path.Base
var _ = runtime.NumCPU
var _ = strconv.Itoa

var count int

type E struct {
	msg  string
	err  error
	pc   uintptr
	p    *int
	Any  any
	next *E
}

func (e *E) Error() string { return e.msg }

func (e *E) Cause() error { return e.err }

//lean:ensures true
func Text(format string, args ...any) string { return fmt.Sprintf(format, args...) }
`

// A Format method that fmt can run in fmt.Sprintf(format, args...) is accepted only
// if it ends and has no effect but the text (issue #1630).
func TestFreeFormat(t *testing.T) {
	format := func(body string) string {
		return "func (e *E) Format(s fmt.State, verb rune) {\n" + body + "\n}\n"
	}
	gen := func(src string) error {
		header := freeFormatHeader
		if strings.Contains(src, "slog.") {
			header = strings.Replace(header, "import (\n", "import (\n\t\"log/slog\"\n", 1)
		}
		_, err := Sources(map[string][]byte{"p.go": []byte(header + src)}, Options{})
		return err
	}
	for name, src := range map[string]string{
		"empty": format(``),
		"state": format(`if s.Flag('+') { s.Write([]byte(e.msg)) }
w, ok := s.Width(); p, _ := s.Precision(); if ok && w > p { io.WriteString(s, "a") }; fmt.Fprint(s, w); fmt.Fprintln(s, p)`),
		"print":  format(`fmt.Fprintf(s, "%+v\n", e.err)`),
		"cause":  format(`fmt.Fprintf(s, "%+v\n", e.Cause())`),
		"helper": format(`h(s, verb)`) + `func h(s fmt.State, verb rune) { for i := range 3 { fmt.Fprint(s, i) } }`,
		"other-verb": format(`switch verb {
case 'v': e.Format(s, 's'); e.Format(s, 'd')
case 's', 'q': io.WriteString(s, e.msg)
default: io.WriteString(s, "?") }`),
		"fallthrough": format(`switch verb {
case 'v': fallthrough
case 's': io.WriteString(s, e.msg)
case 'x': e.Format(s, 'v') }`),
		"pc": format(`fn := runtime.FuncForPC(e.pc); if fn == nil { return }; f, l := fn.FileLine(e.pc)
io.WriteString(s, path.Base(f)); io.WriteString(s, strconv.Itoa(l)); io.WriteString(s, fn.Name())`),
		"own-error": format(`io.WriteString(s, e.Error())`),
		// The print calls Format with the verb of its format, 'd'.
		"print-verb": `type N struct{ e int }
func (n N) Format(s fmt.State, verb rune) { switch verb { case 'v': fmt.Fprintf(s, "%d", n) } }`,
	} {
		t.Run("good "+name, func(t *testing.T) {
			if err := gen(src); err != nil {
				t.Fatal(err)
			}
		})
	}
	for name, src := range map[string]string{
		"write-var":        format(`count++`),
		"write-field":      format(`e.msg = ""`),
		"write-pointer":    format(`*e.p = 1`),
		"append":           format(`_ = append([]byte(nil), 1)`),
		"loop":             format(`for { }`),
		"loop-one-verb":    format(`switch verb { case 'x': for { } }`),
		"loop-flag":        format(`if s.Flag('#') { for { } }`),
		"loop-default":     format(`switch verb { case 'v': default: for { } }`),
		"loop-after":       format(`switch verb { case 'v': return }; for { }`),
		"loop-fallthrough": format(`switch verb { case 'v': fallthrough; case 's': for { } }`),
		"loop-init":        format(`switch f(); verb { case 'v': }`) + `func f() { for { } }`,
		"self":             format(`e.Format(s, verb)`),
		"self-verb":        format(`switch verb { case 'v': e.Format(s, 'v') }`),
		"self-cycle":       format(`switch verb { case 'v': e.Format(s, 's'); case 's': e.Format(s, 'v') }`),
		"self-default":     format(`switch verb { case 'v': ; default: e.Format(s, verb) }`),
		"self-fallthrough": format(`switch verb { case 'v': fallthrough; case 's': e.Format(s, 'v') }`),
		"helper-verb":      format(`h(s, verb)`) + `func h(s fmt.State, verb rune) { switch verb { case 'x': for { } } }`,
		"std-value": `type N struct{ v slog.Value }
func (n N) Format(s fmt.State, verb rune) { switch verb { case 'v': fmt.Fprintf(s, "%s", n.v); case 's': } }`,
		"cause-promoted": `type O struct{ e error }; func (o O) Cause() error { return o.e }
type N struct{ O }; func (n N) Error() string { return "" }
func (n N) Format(s fmt.State, verb rune) { fmt.Fprint(s, n.Cause()) }`,
		"self-unknown":  format(`switch verb { case 'v': e.Format(s, verb+1) }`),
		"self-assigned": format(`verb = 'v'; switch verb { case 'v': e.Format(s, 's') }`),
		"self-negative": format(`switch verb { case -1: e.Format(s, -1) }`),
		"self-print":    format(`fmt.Fprintf(s, "%v", e)`),
		"self-sprint":   format(`io.WriteString(s, fmt.Sprint(e))`),
		"self-any":      format(`fmt.Fprint(s, e.Any)`),
		"self-field":    format(`fmt.Fprint(s, e.next)`),
		"self-decimal":  format(`fmt.Fprintf(s, "%d", e.err)`),
		"self-sharp":    format(`fmt.Fprintf(s, "%#v", e.err)`),
		"self-helper":   format(`h(e, s, verb)`) + `func h(e *E, s fmt.State, verb rune) { e.Format(s, verb) }`,
		"self-assign":   format(`e = &E{err: e}; fmt.Fprint(s, e.err)`),
		"cause-assign":  format(`e = &E{err: e}; fmt.Fprint(s, e.Cause())`),
		"cause-other":   format(`x := &E{err: e}; fmt.Fprint(s, x.Cause())`),
		"cause-body":    format(`fmt.Fprint(s, e.Me())`) + `func (e *E) Me() error { return e }`,
		"keep":          `var kept fmt.State` + "\n" + format(`kept = s`),
		"keep-local":    format(`x := s; io.WriteString(x, "a")`),
		"keep-struct":   format(`_ = struct{ s fmt.State }{s}`),
		"keep-any":      format(`fmt.Fprint(s, s)`),
		"assert":        format(`_, _ = s.(io.StringWriter)`),
		"convert":       format(`_ = io.Writer(s)`),
		"method-value":  format(`f := s.Write; f(nil)`),
		"literal":       format(`func() { io.WriteString(s, "a") }()`),
		"go":            format(`go io.WriteString(s, "a")`),
		"defer":         format(`defer io.WriteString(s, "a")`),
		"writer":        format(`h(s)`) + `func h(w io.Writer) { io.WriteString(w, "a") }`,
		"other-state":   format(`h(nil)`) + `func h(s fmt.State) { io.WriteString(s, "a") }`,
		"stdout":        format(`fmt.Println("a")`),
		"other-writer":  format(`io.WriteString(w, "a")`) + `var w io.Writer`,
		"func-zero":     format(`var f runtime.Func; _ = (&f).Name()`),
		"func-param":    format(`h(nil)`) + `func h(f *runtime.Func) { _ = f.Name() }`,
		"func-assign":   format(`f := runtime.FuncForPC(1); f = nil; _ = f.Name()`),
		"embedded":      `type T struct{ fmt.Formatter }`,
		"own-interface": `type T struct{ I }; type I interface{ Format(s fmt.State, verb rune) }`,
		"other-type":    `type Z int; func (Z) Format(s fmt.State, verb rune) { count++ }`,
		"go-string":     `type Z int; func (Z) GoString() string { return "" }`,
		"string":        `type Z int; func (Z) String() string { count++; return "" }`,
		"string-state":  `type Z int; func (Z) String() string { h(nil); return "" }; func h(s fmt.State) { s.Write(nil) }`,
	} {
		t.Run("bad "+name, func(t *testing.T) {
			err := gen(src)
			if err == nil {
				t.Fatal("accepted")
			}
			if !strings.Contains(err.Error(), "an argument of fmt.Sprintf of type any can be printed by") {
				t.Fatal(err)
			}
		})
	}
	// A print whose text the model computes, or that has a model of its own, refuses
	// also a Format method that is pure.
	for name, src := range map[string]string{
		"sprintf-v":  `func G(e error) string { return fmt.Sprintf("%v", e) }`,
		"sprintf-s":  `func G(e error) string { return fmt.Sprintf("a %s", e) }`,
		"sprint":     `func G(e error) string { return fmt.Sprint(e) }`,
		"errorf-w":   `func G(e error) error { return fmt.Errorf("a: %w", e) }`,
		"errorf-v":   `func G(e error) error { return fmt.Errorf("a: %v", e) }`,
		"println":    `func G(e error) { fmt.Println(e) }`,
		"after-free": `func A(e error) string { return fmt.Sprintf("%v", e) + Text("a", e) }`,
	} {
		t.Run("text "+name, func(t *testing.T) {
			err := gen(format(`io.WriteString(s, "b")`) + "//lean:ensures true\n" + src)
			if err == nil || !strings.Contains(err.Error(), "can be printed by the Format method of") {
				t.Fatal(err)
			}
		})
	}
}

func TestSprintlnArgs(t *testing.T) {
	const header = "package p\nimport f \"fmt\"\nvar count int\ntype T int\n"
	const line = "//lean:ensures true\nfunc Line(args ...any) string { return f.Sprintln(args...) }\n"
	for _, method := range []string{"", "func (T) Format(s f.State, v rune) { s.Write([]byte{65}) }"} {
		r, err := Sources(map[string][]byte{"p.go": []byte(header + line + method)}, Options{})
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(r.Gen, "Std.fmtSprintlnArgs args") || !strings.Contains(r.Gen, "GoIO") {
			t.Fatal(r.Gen)
		}
	}
	for _, method := range []string{
		"func (T) Format(s f.State, v rune) { count++ }",
		"func (T) String() string { count++; return \"\" }",
		"func (T) Error() string { count++; return \"\" }",
	} {
		_, err := Sources(map[string][]byte{"p.go": []byte(header + line + method)}, Options{})
		if err == nil || !strings.Contains(err.Error(), "method") {
			t.Errorf("expected callback rejection for %s, got %v", method, err)
		}
	}
}
