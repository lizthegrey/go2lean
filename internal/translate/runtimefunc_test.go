package translate

import (
	"strings"
	"testing"
)

func TestRuntimeFuncForPC(t *testing.T) {
	const header = "package p\nimport rt \"runtime\"\n"
	for _, src := range []string{
		"func F(pc uintptr) string { return rt.FuncForPC(pc).Name() }",
		"func F(pc uintptr) string { fn:=rt.FuncForPC(pc); if fn==nil{return \"unknown\"}; return fn.Name() }",
		"func F(pc uintptr) int { fn:=rt.FuncForPC(pc); if fn==nil{return 0}; _,line:=fn.FileLine(pc);return line }",
		"func F(pc uintptr) bool { return nil != rt.FuncForPC(pc) }",
	} {
		res, err := Sources(map[string][]byte{"p.go": []byte(header + src)}, Options{})
		if err != nil {
			t.Errorf("%s: %v", src, err)
			continue
		}
		if !strings.Contains(res.Gen, "Std.runtimeFuncForPC") || !strings.Contains(res.Gen, "GoIO") {
			t.Error(res.Gen)
		}
	}
	for _, src := range []string{
		"func F() *rt.Func {return rt.FuncForPC(1)}",
		"func F() bool {f:=rt.FuncForPC(1);return f==rt.FuncForPC(1)}",
		"func F() string {f:=rt.FuncForPC(1);g:=f;return g.Name()}",
		"func F() string {f:=rt.FuncForPC(1); f=nil;return f.Name()}",
		"func F() string {f:=rt.FuncForPC(1).Name;return f()}",
		"func F() string {return (*rt.Func).Name(rt.FuncForPC(1))}",
		"func F() string {return new(rt.Func).Name()}",
		"func F() string {f:=func() string{return rt.FuncForPC(1).Name()};return f()}",
	} {
		if _, err := Sources(map[string][]byte{"p.go": []byte(header + src)}, Options{}); err == nil {
			t.Errorf("accepted %s", src)
		}
	}
}
