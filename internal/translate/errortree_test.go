package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestTreeEffect has bodies of Is, As and Unwrap methods that errors.Is, errors.As and
// errors.Unwrap can call, and why each one has an effect that the model does not have,
// or "" for one that has none (issue #872).
func TestTreeEffect(t *testing.T) {
	const (
		is     = "func (e *E) Is(t error) bool { "
		as     = "func (e *E) As(t any) bool { "
		unwrap = "func (e *E) Unwrap() error { "
	)
	for _, tc := range []struct{ method, want string }{
		// Accepted.
		{is + "return t == ErrX }", ""},
		{is + "o, ok := t.(*E); return ok && o.c == e.c }", ""},
		{is + "o, ok := t.(*E); return ok && o != nil && o.c == e.c }", ""},
		{is + "o, ok := t.(*E); if !ok { return false }; return o.c == e.c }", ""},
		{is + "if o, ok := t.(*E); ok && o.c > 0 { return o.c == e.c }; return false }", ""},
		{is + "o, ok := t.(E); return ok || o.c == 1 }", ""},
		{is + "switch o := t.(type) { case *E: return o.c == e.c; case E, nil: return false }; return true }", ""},
		{is + "switch t { case ErrX, nil: return true }; return false }", ""},
		{is + "for _, x := range e.errs { if errors.Is(x, t) { return true }; continue }; return errors.Is(e.err, t) }", ""},
		{is + "x := e.c + len(e.errs); x = x * 2; var y int = x; return y > 1 && strings.Contains(\"ab\", \"a\") }", ""},
		{is + "return fixed == e.c }", ""},
		{as + "if x, ok := t.(**E); ok { *x = e; return true }; return errors.As(e.err, t) }", ""},
		{unwrap + "return e.err }", ""},
		{unwrap + "if e.c == 0 { return nil }; return (*e).err }", ""},
		{unwrap + "x := e.err; if x == nil { x = ErrX }; return x }", ""},
		{unwrap + "var x error; if e.c == 0 { x = e.err }; return x }", ""},
		{unwrap + "for _, x := range e.errs { if x != nil { return x } }; return nil }", ""},
		{unwrap + "return ErrX }", ""},
		{unwrap + "return T(\"a\") }\n\ntype T string\n\nfunc (T) Error() string { return \"t\" }", ""},
		{"func (e *E) Unwrap() (err error) { err = e.err; return }", ""},
		{"func (e *E) Unwrap() []error { return []error{ErrX, e.err} }", ""},
		{"func (e *E) Unwrap() []error { x := e.errs; return x }", ""},
		// An Unwrap with no end (issue #1531).
		{unwrap + "return e }", "(issue #1531)"},
		{unwrap + "if e.c == 0 { return nil }; return &E{c: 1} }", "(issue #1531)"},
		{unwrap + "x := e; return x }", "(issue #1531)"},
		{unwrap + "x := &E{err: e}; return x.err }", "it"},
		{unwrap + "x := e.err; if e.c > 0 { x = e }; return x }", "(issue #1531)"},
		{unwrap + "return loop }\n\nvar loop = &E{c: 1}", "it reads the variable loop"},
		{unwrap + "return loop }\n\nvar loop error = &E{c: 1}", "it reads the variable loop"},
		{"func (e *E) Unwrap() (err error) { err = e; return }", "(issue #1531)"},
		{"func (e *E) Unwrap() []error { return []error{ErrX, e} }", "(issue #1531)"},
		{"func (e E) Unwrap() error { return e }", "(issue #1531)"},
		{"func (e E) Unwrap() error { return &e }", "it"},
		{unwrap + "if x, ok := any(e).(error); ok { return x }; return nil }", "(issue #1531)"},
		{unwrap + "x, _ := error(e).(interface{ error }); return x }", "(issue #1531)"},
		{unwrap + "x, _ := any(e).(*E); return x }", "(issue #1531)"},
		{unwrap + "var x, _ = any(e).(error); return x }", "does not know to have no effect"},
		{unwrap + "x := error(e); if e.c > 0 { x = e.err }; return x }", "(issue #1531)"},
		{unwrap + "return errors.Join(e) }", "(issue #1531)"},
		// A zero value that is not nil, or can be a nil pointer in an error.
		{unwrap + "var x *E; return x }", "(issue #1531)"},
		{unwrap + "return e.p }", "(issue #1531)"},
		{unwrap + "var x error; x = e.p; return x }", "(issue #1531)"},
		{unwrap + "x, _ := e.err.(*E); return x }", "(issue #1531)"},
		{"func (e E) Unwrap() error { x, _ := e.err.(E); return x }", "(issue #1531)"},
		{"func (e *E) Unwrap() []error { return []error{e.p} }", "(issue #1531)"},
		{unwrap + "return e.err }\n\ntype Q struct{ c int }\n\ntype B struct{ q Q }\n\nfunc (Q) Error() string { return \"q\" }\n\nfunc (Q) Unwrap() error { var b B; return b.q }", "(issue #1531)"},
		{unwrap + "return e.err }\n\ntype G[T error] struct{ C int }\n\nfunc (G[T]) Error() string { return \"g\" }\n\nfunc (g G[T]) Unwrap() error { var z T; return z }\n\ntype W struct{ G[W] }", "(issue #1531)"},
		{unwrap + "return e.err }\n\ntype H struct{ e E }\n\nfunc (H) Error() string { return \"h\" }\n\nfunc (h *H) Unwrap() error { return h.e }", ""},
		{unwrap + "x, ok := e.err.(interface{ error }); if !ok { return nil }; return x }", ""},
		{unwrap + "var x K; return x }", ""},
		{"func (e *E) Unwrap() []error { return e.errs }", ""},
		// Another method with the name: package errors does not call it.
		{"func (e *E) Is(n int) bool { N++; return false }", ""},
		// An effect.
		{is + "N++; return false }", "a statement other than"},
		{is + "N = 1; return false }", "it writes the variable N"},
		{is + "N += 1; return false }", "an assignment with an operation"},
		{is + "e.c = 1; return false }", "it writes a field or an element"},
		{is + "e.errs[0] = nil; return false }", "it writes a field or an element"},
		{is + "*e = E{}; return false }", "it writes memory behind a pointer"},
		{is + "if x, ok := t.(*E); ok { *x = E{} }; return false }", "it writes memory behind a pointer"},
		{is + "bump(); return false }", "a statement other than"},
		{is + "return bump() }", "it calls p.bump"},
		{is + "return e.bump() }", "it calls the method bump"},
		{is + "return e.f() }", "it calls a function value"},
		{is + "return func() bool { N++; return true }() }", "it calls a function value"},
		{is + "defer bump(); return false }", "a statement other than"},
		{is + "go bump(); return false }", "a statement other than"},
		{is + "for { } }", "a statement other than"},
		{is + "for range e.m { }; return false }", "a range other than"},
		{is + "return errors.Is(e, t) }", "it calls errors.Is"},
		{is + "return errors.Is(e.err, e) }", "it calls errors.Is"},
		{unwrap + "return errors.Unwrap(e.err) }", "it calls errors.Unwrap"},
		// Another answer the next time.
		{is + "return N > 0 }", "which can change"},
		// A panic.
		{is + "panic(1) }", "a statement other than"},
		{is + "return t.(*E).c == 1 }", "a pointer that is not its receiver"},
		{is + "return t.(E).c == 1 }", "does not know to have no effect"},
		{is + "o, _ := t.(*E); return o.c == 1 }", "a pointer that is not its receiver"},
		{is + "o, ok := t.(*E); return o.c == 1 && ok }", "a pointer that is not its receiver"},
		{is + "o, ok := t.(*E); return ok || o.c == 1 }", "a pointer that is not its receiver"},
		{is + "o, ok := t.(*E); if ok || e.c > 0 { return o.c == 1 }; return false }", "a pointer that is not its receiver"},
		{is + "o, ok := t.(*E); if ok { return true }; return o.c == 1 }", "a pointer that is not its receiver"},
		{is + "o, ok := t.(*E); if !ok { return o.c == 1 }; return false }", "a pointer that is not its receiver"},
		{is + "o, ok := t.(*E); if !ok { N := 1; _ = N }; return o.c == 1 }", "a pointer that is not its receiver"},
		{is + "o, ok := t.(*E); ok = true; return ok && o.c == 1 }", "it writes the variable ok again"},
		{is + "o, ok := t.(*E); o = nil; return ok && o.c == 1 }", "it writes the variable o again"},
		{is + "o, ok := e.err.(*E); return ok && o.c == 1 }", "a pointer that is not its receiver"},
		{is + "t = e.err; return t == ErrX }", "it writes the variable t again"},
		{is + "e = nil; return e.c == 1 }", "a pointer that is not its receiver"},
		{is + "return e.p.c == 1 }", "a pointer that is not its receiver"},
		{is + "return e.errs[0] == nil }", "does not know to have no effect"},
		{is + "return e.c / e.c == 1 }", "does not know to have no effect"},
		{is + "return e.err == e.v }", "it compares interface values"},
		{is + "switch e.v { case e.err: return true }; return false }", "it compares interface values"},
		{as + "return t == e.v }", "it compares interface values"},
		{"type G struct{ *E }\n\nfunc (e *E) Is(t error) bool { return false }", "a call of errors.Is can run the method Is of G"},
	} {
		src := "package p\n\nimport (\n\t\"errors\"\n\t\"strings\"\n)\n\nvar _ = strings.Contains\n\nvar ErrX = errors.New(\"x\")\n\nvar fixed = 1\n\nvar N int\n\n" +
			"type E struct {\n\tc    int\n\terr  error\n\terrs []error\n\tv    any\n\tp    *E\n\tf    func() bool\n\tm    map[int]int\n}\n\n" +
			"func (e E) Error() string { return \"e\" }\n\nfunc (e *E) bump() bool { N++; return true }\n\nfunc bump() bool { N++; return true }\n\n" +
			tc.method + "\n\ntype K struct{ n int }\n\nfunc (K) Error() string { return \"k\" }\n\n" +
			"//lean:ensures true\nfunc F(err error) int {\n\tN = 0\n\tvar k K\n\t_ = errors.As(err, &k)\n\t_ = errors.Is(err, ErrX)\n\t_ = errors.Unwrap(err)\n\treturn N\n}\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
		if tc.want == "" && err != nil || tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want) || !strings.Contains(err.Error(), "issue #872")) {
			t.Errorf("%s\n\terror = %v\n\twant %q", tc.method, err, tc.want)
		}
	}
}

// TestTreeEffectDep has an error type of another package whose methods have an effect, or
// have none, also one that a struct of this package embeds.
func TestTreeEffectDep(t *testing.T) {
	dir := writeFiles(t, map[string]string{
		"go.mod":     "module m\n\ngo 1.24\n",
		"bad/d.go":   "package bad\n\nvar n int\n\ntype e[T any] struct{ v T }\n\nfunc (e[T]) Error() string { return \"e\" }\n\nfunc (e[T]) Is(error) bool { n++; return false }\n\nfunc New() error { return e[int]{} }\n\nfunc One() int { return 1 }\n",
		"good/d.go":  "package good\n\ntype E[T any] struct{ Err error }\n\nfunc (E[T]) Error() string { return \"e\" }\n\nfunc (e E[T]) Unwrap() error { return e.Err }\n\nfunc One() int { return 1 }\n",
		"bad2/p.go":  "package bad2\n\nimport (\n\t\"errors\"\n\n\t\"m/bad\"\n)\n\nvar ErrX = errors.New(\"x\")\n\n//lean:ensures true\nfunc F(err error) bool { return errors.Is(err, ErrX) && bad.One() == 1 }\n",
		"good2/p.go": "package good2\n\nimport (\n\t\"errors\"\n\n\t\"m/good\"\n)\n\nvar ErrX = errors.New(\"x\")\n\ntype W struct{ good.E[int] }\n\n//lean:ensures true\nfunc F(err error) bool { return errors.Is(err, ErrX) && good.One() == 1 }\n",
	})
	if _, err := Dir(filepath.Join(dir, "bad2"), Options{}); err == nil || !strings.Contains(err.Error(), "(issue #872)") {
		t.Errorf("bad2: error = %v", err)
	}
	if _, err := Dir(filepath.Join(dir, "good2"), Options{}); err != nil {
		t.Errorf("good2: error = %v", err)
	}
}
