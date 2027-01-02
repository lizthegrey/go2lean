package translate

import (
	"regexp"
	"strings"
	"testing"
)

// TestStdHolds: F prints an error, or calls its Error, and the program has a type whose text
// is code that changes N, or that can panic, behind a value of the standard library (issues
// #826 and #961). A package has one case, because an error message names one type.
func TestStdHolds(t *testing.T) {
	const (
		text = "type A struct{ n int }\nfunc (A) String() string { N++; return \"\" }\n"
		addr = text + "func (A) Network() string { return \"\" }\n"
		// E is not in the model: it is generic.
		holds  = text + "type E[T any] struct { v reflect.Value; t T }\nfunc (e E[T]) Error() string { return fmt.Sprint(e.v) }\n"
		assert = "type E[T any] struct{ t T }\nfunc (e E[T]) Error() string { if v, ok := any(e.t).("
		sprint = "); ok { return fmt.Sprint(v) }; return \"\" }\n"
	)
	for _, c := range []struct {
		name, code, want string // want is "" if go2lean accepts F
		direct           bool   // F calls Error, and does not print
	}{
		{"address", addr, "String method of A", false},
		{"address behind a pointer", "type A struct{ n int }\nfunc (a *A) String() string { a.n++; return \"\" }\nfunc (*A) Network() string { return \"\" }\n", "String method of *A", false},
		{"address in a direct call", addr, "*net.OpError, which calls a method of a net.Addr: A", true},
		{"address in an Error", addr + "type E[T any] struct { e error; t T }\nfunc (e E[T]) Error() string { return e.e.Error() }\n", "of a *net.OpError calls a method of A", true},
		{"address in an Error that prints", addr + "type E[T any] struct { e error; t T }\nfunc (e E[T]) Error() string { return fmt.Sprint(e.e) }\n", "String method of A", true},
		{"address that can panic", "type A[T any] struct{ s []T }\nfunc (a A[T]) String() string { _ = a.s[0]; return \"\" }\nfunc (A[T]) Network() string { return \"\" }\n", "net.Addr: A[T any]", true},
		{"reflect.Value", holds, "String method of A", false},
		{"reflect.Value in a direct call", holds, "String method of A", true},
		{"interface of a reflect.Value", text + assert + "interface{ Kind() reflect.Kind }" + sprint, "String method of A", false},
		{"interface of a sql.Null", text + assert + "interface{ Value() (driver.Value, error) }" + sprint, "String method of A", false},
		{"context", text + assert + "context.Context" + sprint, "String method of A", false},
		{"attribute of slog", text + assert + "slog.Attr" + sprint, "String method of A", false},
		{"map of expvar", text + assert + "*expvar.Map" + sprint, "String method of A", false},
		{"function of expvar", assert + "expvar.Func" + sprint, "String method of expvar.Func", false},

		{"no address", text, "", false},
		{"no address in a direct call", text, "", true},
		{"address with no effect", "type A struct{ n int }\nfunc (A) String() string { return \"\" }\nfunc (A) Network() string { return \"\" }\n", "", true},
		{"time", text + "type E[T any] struct { v time.Time; t T }\nfunc (e E[T]) Error() string { return fmt.Sprint(e.v) }\n", "", false},
		{"interface out of the text of an error", text + "type K interface{ Kind() reflect.Kind }\ntype k struct{ n int }\nfunc (k) Kind() reflect.Kind { return 0 }\n//lean:may_panic\nfunc G(v K) { fmt.Println(v) }\n", "", false},
		{"interface that no such value has", text + assert + "interface{ Area() int }" + sprint, "", false},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			use := "fmt.Println(err)"
			if c.direct {
				use = "_ = err.Error()"
			}
			src := "var N int\n" + c.code + "//lean:may_panic\n//lean:ensures r == 0\nfunc F(err error) (r int) { N = 0; " + use + "; return N }\n"
			imports := "package p\n"
			for _, p := range []string{"context", "database/sql/driver", "expvar", "fmt", "log/slog", "reflect", "time"} {
				if regexp.MustCompile(`\b` + p[strings.LastIndex(p, "/")+1:] + `\.[A-Z]`).MatchString(src) {
					imports += "import \"" + p + "\"\n"
				}
			}
			_, err := Sources(map[string][]byte{"p.go": []byte(imports + src)}, Options{})
			at := "an argument of fmt.Println"
			if c.direct {
				at = "a call of Error() of an error"
			}
			found := false
			if err != nil {
				for _, l := range strings.Split(err.Error(), "\n") {
					found = found || strings.Contains(l, at) && strings.Contains(l, c.want)
				}
			}
			if found != (c.want != "") {
				t.Errorf("got the error %v, want one with %q", err, c.want)
			}
		})
	}
}
