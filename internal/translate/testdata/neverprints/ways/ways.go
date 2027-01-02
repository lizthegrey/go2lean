// Package ways has a function for each way to run the String method of a value. Most have no
// model, but a trusted function of another package can call them.
package ways

import (
	"encoding/json"
	"errors"
	"fmt"
	"iter"
	"log"
	"reflect"
	"sort"
	"strings"
	"text/template"
)

type stringer = fmt.Stringer

func Anon(x any) { _ = x.(interface{ String() string }).String() }

func Switch(x any) {
	switch s := x.(type) {
	case stringer:
		_ = s.String()
	}
}

func MethodExpr(x any) { _ = stringer.String(x.(stringer)) }

func MethodValue(x any) { f := x.(stringer).String; _ = f() }

func Embedded(x any) { _ = struct{ stringer }{x.(stringer)}.String() }

func Reflect(x any) { reflect.ValueOf(x).MethodByName("String").Call(nil) }

func ReflectIndex(x any) { reflect.ValueOf(x).Method(0).Call(nil) }

func Closure(x any) { f := func(y any) { _ = fmt.Sprint(y) }; f(x) }

func Table(x any) { fs := []func(...any) string{fmt.Sprint}; _ = fs[0](x) }

var print = fmt.Sprint

func Variable(x any) { _ = print(x) }

func Deferred(x any) { defer fmt.Sprint(x) }

func Error(x any) error { return errors.Join(fmt.Errorf("%v", x)) }

func Writer(x any) { var b strings.Builder; fmt.Fprint(&b, x) }

func Log(x any) { log.Print(x) }

func JSON(x any) { json.Marshal(map[any]int{x: 1}) }

func Template(x any) {
	var b strings.Builder
	template.Must(template.New("a").Parse("{{.}}")).Execute(&b, x)
}

func Hook(x any) {
	sort.Slice([]int{1, 2}, func(i, j int) bool { _ = fmt.Sprint(x); return i < j })
}

func seq(x any) iter.Seq[int] {
	return func(yield func(int) bool) { _ = fmt.Sprint(x); yield(1) }
}

func Iterator(x any) {
	for range seq(x) {
	}
}
