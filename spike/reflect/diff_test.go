package reflect

import (
	"bytes"
	"encoding/hex"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"
	"unsafe"
)

// The test of the model of reflect.Value in lean/Go2Lean/ReflectTree.lean (issue #1910): each operation, on a
// value of each kind, below an exported, an embedded and a hidden field, with two levels, must give
// the same result as the reflect of Go, or panic where Go panics, and must leave the same value
// behind. It needs Lean (lake), and the root Lake package built.

// A root has a value of the type K in each of the ways to get to one.
type root[K any] struct {
	Exp mid[K]
	hid mid[K]
	Mid[K]
	mid[K]
	PExp *in[K]
	phid *in[K]
	Nil  *in[K]
	*PIn[K]
	*pin[K]
	S []in[K]
	s []in[K]
	A [2]in[K]
}

type (
	Mid[K any] struct {
		X K
		x K
		In[K]
		in[K]
	}
	mid[K any] struct {
		X K `env:"a" b:"c"`
		x K
		In[K]
		in[K]
	}
	In[K any]  struct{ X, x K }
	in[K any]  struct{ X, x K }
	PIn[K any] struct{ X, x K }
	pin[K any] struct{ X, x K }
)

type (
	Bool   bool
	Int    int
	hidden int
	Uint8  uint8
	String string
	Bytes  []byte
	// Embeds embeds types that are not structs.
	Embeds struct {
		Int
		hidden
		*String
		_ int
		slice
		array
	}
	slice []elem
	array [2]elem
	elem  struct{ X, x int }
	// Blank has a field that does not count in IsZero.
	Blank struct {
		A int
		_ int
		B string
	}
	Mixed struct {
		A int
		F float64
	}
)

// fill makes a root. It calls vals for each field, so that no two fields share memory.
func fill[K any](vals func() (K, K)) root[K] {
	a := func() K { a, _ := vals(); return a }
	b := func() K { _, b := vals(); return b }
	i := func() in[K] { return in[K]{a(), b()} }
	m := func() mid[K] { return mid[K]{b(), a(), In[K]{a(), b()}, in[K]{b(), a()}} }
	p, q := i(), i()
	return root[K]{
		Exp: m(), hid: m(), Mid: Mid[K]{a(), b(), In[K]{b(), a()}, in[K]{a(), b()}}, mid: m(),
		PExp: &p, phid: &q, PIn: &PIn[K]{a(), b()}, pin: &pin[K]{b(), a()},
		S: []in[K]{i(), i()}, s: []in[K]{i()}, A: [2]in[K]{i(), i()},
	}
}

// A tree makes the value of a test. Each call gives new memory.
type tree struct {
	name string
	make func() any // a pointer to a root, or a root
}

func trees() []tree {
	var ts []tree
	add := func(name string, ptr, val func() any) {
		ts = append(ts, tree{name, ptr}, tree{name + ", a copy", val})
	}
	ptr := func(s string) *string { return &s }
	addK[bool](add, func() (bool, bool) { return false, true })
	addK[Bool](add, func() (Bool, Bool) { return true, false })
	addK[string](add, func() (string, string) { return "", "é\xff" })
	addK[String](add, func() (String, String) { return "a", "" })
	addK[int](add, func() (int, int) { return 0, math.MinInt64 })
	addK[int8](add, func() (int8, int8) { return 0, -128 })
	addK[int16](add, func() (int16, int16) { return 7, 0 })
	addK[int32](add, func() (int32, int32) { return 0, -7 })
	addK[int64](add, func() (int64, int64) { return math.MaxInt64, 0 })
	addK[Int](add, func() (Int, Int) { return 0, 1 })
	addK[uint](add, func() (uint, uint) { return 0, math.MaxUint64 })
	addK[uint8](add, func() (uint8, uint8) { return 255, 0 })
	addK[Uint8](add, func() (Uint8, Uint8) { return 0, 3 })
	addK[uint16](add, func() (uint16, uint16) { return 0, 9 })
	addK[uint32](add, func() (uint32, uint32) { return 0, 9 })
	addK[uint64](add, func() (uint64, uint64) { return 0, 9 })
	addK[uintptr](add, func() (uintptr, uintptr) { return 0, 9 })
	addK[*int](add, func() (*int, *int) { return nil, new(int) })
	addK[**string](add, func() (**string, **string) { p := ptr("x"); return nil, &p })
	addK[*Mixed](add, func() (*Mixed, *Mixed) { return nil, &Mixed{} })
	addK[[]byte](add, func() ([]byte, []byte) { return nil, []byte{} })
	addK[Bytes](add, func() (Bytes, Bytes) { return Bytes("ab"), nil })
	addK[[]Uint8](add, func() ([]Uint8, []Uint8) { return []Uint8{1}, nil })
	addK[[]string](add, func() ([]string, []string) { return []string{"a", ""}, nil })
	addK[[]*int](add, func() ([]*int, []*int) { return []*int{nil, new(int)}, nil })
	addK[*[2]int](add, func() (*[2]int, *[2]int) { return nil, &[2]int{3, 4} })
	addK[[2]int](add, func() ([2]int, [2]int) { return [2]int{}, [2]int{0, 1} })
	addK[[0]int](add, func() ([0]int, [0]int) { return [0]int{}, [0]int{} })
	addK[[2]*int](add, func() ([2]*int, [2]*int) { return [2]*int{}, [2]*int{nil, new(int)} })
	addK[[1][]int](add, func() ([1][]int, [1][]int) { return [1][]int{}, [1][]int{{}} })
	addK[struct{}](add, func() (struct{}, struct{}) { return struct{}{}, struct{}{} })
	addK[Embeds](add, func() (Embeds, Embeds) {
		s := String("x")
		return Embeds{}, Embeds{1, 2, &s, 3, slice{{1, 2}}, array{{3, 4}}}
	})
	addK[Blank](add, func() (Blank, Blank) { return blankSet(), Blank{B: "b"} })
	addK[Mixed](add, func() (Mixed, Mixed) { return Mixed{}, Mixed{1, 2} })
	addK[float32](add, func() (float32, float32) { return 0, 1 })
	addK[float64](add, func() (float64, float64) { return 0, 1 })
	addK[complex64](add, func() (complex64, complex64) { return 0, 1 })
	addK[complex128](add, func() (complex128, complex128) { return 0, 1 })
	addK[any](add, func() (any, any) { return nil, 1 })
	addK[fmt.Stringer](add, func() (fmt.Stringer, fmt.Stringer) { return nil, reflect.ValueOf(1) })
	addK[map[string]int](add, func() (map[string]int, map[string]int) { return nil, map[string]int{} })
	addK[chan int](add, func() (chan int, chan int) { return nil, make(chan int) })
	addK[func()](add, func() (func(), func()) { return nil, func() {} })
	addK[unsafe.Pointer](add, func() (unsafe.Pointer, unsafe.Pointer) { return nil, unsafe.Pointer(new(int)) })
	return ts
}

// blankSet makes a Blank whose field _ is not 0. Go drops the value of such a field in a literal.
func blankSet() Blank {
	var b Blank
	(*[2]int)(unsafe.Pointer(&b))[1] = 1
	return b
}

func addK[K any](add func(name string, ptr, val func() any), vals func() (K, K)) {
	t := reflect.TypeFor[K]().String()
	add(t, func() any { r := fill(vals); return &r }, func() any { return fill(vals) })
}

func name(s string) string {
	if s == "" {
		return "-"
	}
	return strings.ReplaceAll(s, " ", "_")
}

func b2i(b bool) int {
	if b {
		return 1
	}
	return 0
}

// typeText writes a type as the Lean side reads it.
func typeText(t reflect.Type) string {
	n := "-"
	if t.Name() != "" && t.PkgPath() != "" {
		n = name(t.PkgPath() + "." + t.Name())
	}
	switch k := t.Kind(); k {
	case reflect.Bool, reflect.String:
		return fmt.Sprintf("%v %s", k, n)
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return fmt.Sprintf("int %s %v", n, k)
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return fmt.Sprintf("uint %s %v", n, k)
	case reflect.Pointer, reflect.Slice:
		return fmt.Sprintf("%v %s %s", k, n, typeText(t.Elem()))
	case reflect.Array:
		return fmt.Sprintf("array %s %d %s", n, t.Len(), typeText(t.Elem()))
	case reflect.Struct:
		var b strings.Builder
		fmt.Fprintf(&b, "struct %s ", n)
		for i := range t.NumField() {
			f := t.Field(i)
			fmt.Fprintf(&b, "%s %d %d %s %s ", name(f.Name), b2i(f.IsExported()), b2i(f.Anonymous), name(string(f.Tag)), typeText(f.Type))
		}
		return b.String() + ")"
	default:
		return fmt.Sprintf("opaque %s %s", n, name(k.String()))
	}
}

// valueText writes a value. It only reads, so it also works below a hidden field.
func valueText(v reflect.Value) string {
	switch v.Kind() {
	case reflect.Bool:
		return fmt.Sprintf("b%d", b2i(v.Bool()))
	case reflect.String:
		return "s " + name(hex.EncodeToString([]byte(v.String())))
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return fmt.Sprintf("i %d", v.Int())
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return fmt.Sprintf("u %d", v.Uint())
	case reflect.Pointer:
		if v.IsNil() {
			return "nil"
		}
		return "& " + valueText(v.Elem())
	case reflect.Slice, reflect.Array, reflect.Struct:
		if v.Kind() == reflect.Slice && v.IsNil() {
			return "nil"
		}
		n := 0
		if v.Kind() == reflect.Struct {
			n = v.NumField()
		} else {
			n = v.Len()
		}
		var b strings.Builder
		if v.Kind() == reflect.Slice {
			b.WriteString("[ ")
		} else {
			b.WriteString("( ")
		}
		for i := range n {
			if v.Kind() == reflect.Struct {
				b.WriteString(valueText(v.Field(i)) + " ")
			} else {
				b.WriteString(valueText(v.Index(i)) + " ")
			}
		}
		return b.String() + ")"
	default:
		return fmt.Sprintf("o%d", b2i(v.IsZero()))
	}
}

// paths gives the path to each place below v, and v itself: f i is Field(i), x i is Index(i), and
// e is Elem. The Elem of a nil pointer gives the zero Value.
func paths(v reflect.Value, at string, out []string) []string {
	out = append(out, at)
	switch v.Kind() {
	case reflect.Pointer:
		out = paths(v.Elem(), at+"e ", out)
	case reflect.Struct:
		for i := range v.NumField() {
			out = paths(v.Field(i), fmt.Sprintf("%sf %d ", at, i), out)
		}
	case reflect.Slice, reflect.Array:
		for i := range v.Len() {
			out = paths(v.Index(i), fmt.Sprintf("%sx %d ", at, i), out)
		}
	}
	return out
}

func walk(v reflect.Value, path string) reflect.Value {
	ws := strings.Fields(path)
	for i := 0; i < len(ws); i++ {
		if ws[i] == "e" {
			v = v.Elem()
			continue
		}
		var n int
		fmt.Sscan(ws[i+1], &n)
		if ws[i] == "f" {
			v = v.Field(n)
		} else {
			v = v.Index(n)
		}
		i++
	}
	return v
}

// An op is an operation: its text for the Lean side, and what it does in Go. An operation that
// writes gives "ok".
type op struct {
	text string
	run  func(v, x reflect.Value) string
}

// show is what a Value is, without its value. Only Interface tells if a Value is read-only.
func show(v reflect.Value) string {
	ro := v.IsValid() && !v.CanInterface()
	return fmt.Sprintf("%v %v %v %v", v.Kind(), v.CanAddr(), v.CanSet(), ro)
}

func ops() []op {
	get := func(text string, f func(v reflect.Value) any) op {
		return op{text, func(v, _ reflect.Value) string { return fmt.Sprint(f(v)) }}
	}
	set := func(text string, f func(v reflect.Value)) op {
		return op{text, func(v, _ reflect.Value) string { f(v); return "ok" }}
	}
	all := []op{
		get("Kind", func(v reflect.Value) any { return v.Kind() }),
		get("IsValid", func(v reflect.Value) any { return v.IsValid() }),
		get("CanAddr", func(v reflect.Value) any { return v.CanAddr() }),
		get("CanSet", func(v reflect.Value) any { return v.CanSet() }),
		get("CanInterface", func(v reflect.Value) any { return v.CanInterface() }),
		get("Interface", func(v reflect.Value) any { return valueText(reflect.ValueOf(v.Interface())) }),
		get("IsNil", func(v reflect.Value) any { return v.IsNil() }),
		get("Elem", func(v reflect.Value) any { return show(v.Elem()) }),
		get("NumField", func(v reflect.Value) any { return v.NumField() }),
		get("Len", func(v reflect.Value) any { return v.Len() }),
		get("Bool", func(v reflect.Value) any { return v.Bool() }),
		get("Int", func(v reflect.Value) any { return v.Int() }),
		get("Uint", func(v reflect.Value) any { return v.Uint() }),
		get("String", func(v reflect.Value) any { return hex.EncodeToString([]byte(v.String())) }),
		get("IsZero", func(v reflect.Value) any { return v.IsZero() }),
		set("SetZero", func(v reflect.Value) { v.SetZero() }),
		set("SetZero", func(v reflect.Value) { v.Set(reflect.Zero(v.Type())) }),
		set("SetNew", func(v reflect.Value) { v.Set(reflect.New(v.Type().Elem())) }),
		{"Set", func(v, x reflect.Value) string { v.Set(x); return "ok" }},
	}
	for _, i := range []int{-1, 0, 1, 99} {
		all = append(all,
			get(fmt.Sprintf("typeField %d", i), func(v reflect.Value) any {
				f := v.Type().Field(i)
				return fmt.Sprintf("%s %v %v %s %v", f.Name, f.IsExported(), f.Anonymous, strings.ReplaceAll(string(f.Tag), " ", "_"), name(f.Type.Kind().String()))
			}),
			get(fmt.Sprintf("Field %d", i), func(v reflect.Value) any { return show(v.Field(i)) }),
			get(fmt.Sprintf("Index %d", i), func(v reflect.Value) any { return show(v.Index(i)) }))
	}
	for _, i := range []int64{0, -1, 127, 128, -129, 1 << 16, 1<<40 + 5, math.MinInt64, math.MaxInt64} {
		all = append(all,
			get(fmt.Sprintf("OverflowInt %d", i), func(v reflect.Value) any { return v.OverflowInt(i) }),
			set(fmt.Sprintf("SetInt %d", i), func(v reflect.Value) { v.SetInt(i) }))
	}
	for _, u := range []uint64{0, 255, 256, 1<<32 + 7, math.MaxUint64} {
		all = append(all,
			get(fmt.Sprintf("OverflowUint %d", u), func(v reflect.Value) any { return v.OverflowUint(u) }),
			set(fmt.Sprintf("SetUint %d", u), func(v reflect.Value) { v.SetUint(u) }))
	}
	for _, s := range []string{"", "b\x00\xff"} {
		h := name(hex.EncodeToString([]byte(s)))
		all = append(all,
			set("SetString "+h, func(v reflect.Value) { v.SetString(s) }),
			set("SetBytesOf "+h, func(v reflect.Value) { v.Set(reflect.ValueOf([]byte(s))) }))
	}
	for _, b := range []bool{false, true} {
		all = append(all, set(fmt.Sprintf("SetBool %v", b), func(v reflect.Value) { v.SetBool(b) }))
	}
	for _, n := range []int{-1, 0, 2} {
		all = append(all, set(fmt.Sprintf("SetMakeSlice %d", n), func(v reflect.Value) { v.Set(reflect.MakeSlice(v.Type(), n, n)) }))
	}
	return all
}

const outside = "not in the model"

func TestDiff(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	var in, want, where, kinds []string
	for _, tr := range trees() {
		v := reflect.ValueOf(tr.make())
		in = append(in, "T "+typeText(v.Type()), "V "+valueText(v))
		ps := paths(v, "", nil)
		for i, p := range ps {
			for _, o := range ops() {
				args := []string{""}
				if o.text == "Set" {
					// The other places with a value of K, near and far.
					args = []string{p, ps[(i+1)%len(ps)], ps[(i+3)%len(ps)], ps[(i+7)%len(ps)], ps[len(ps)-1]}
				}
				for _, q := range args {
					in = append(in, p+"| "+q+"| "+o.text)
					r := reflect.ValueOf(tr.make())
					res, kind := "", ""
					func() {
						defer func() {
							if recover() != nil {
								res = "panic"
							}
						}()
						v, x := walk(r, p), walk(r, q)
						kind = v.Kind().String()
						res = o.run(v, x)
						if res == "ok" {
							res += " " + valueText(r)
						}
					}()
					want = append(want, res)
					where = append(where, fmt.Sprintf("%s: %q.%s (argument %q)", tr.name, p, o.text, q))
					kinds = append(kinds, strings.Fields(o.text)[0]+" "+kind)
				}
			}
		}
	}
	lean := runLean(t, in)
	if len(lean) != len(want) {
		t.Fatalf("Lean printed %d lines, Go %d", len(lean), len(want))
	}
	bad := 0
	count := map[string]int{}
	seen := map[string]*[3]int{} // operation and kind: results, panics, outside the model
	for i := range want {
		c := seen[kinds[i]]
		if c == nil {
			c = new([3]int)
			seen[kinds[i]] = c
		}
		switch {
		case lean[i] == outside:
			c[2]++
			count[outside]++
			continue
		case want[i] == "panic":
			c[1]++
			count["panic"]++
		default:
			c[0]++
			count["result"]++
		}
		if lean[i] != want[i] {
			if bad++; bad <= 20 {
				t.Errorf("%s: Go %q, Lean %q", where[i], want[i], lean[i])
			}
		}
	}
	if bad > 20 {
		t.Errorf("and %d more", bad-20)
	}
	checkList(t, seen)
	t.Logf("%d operations: %d with a result, %d that panic, %d outside the model", len(want), count["result"], count["panic"], count[outside])
}

// TestOldValue takes a Value x, then writes v, which is x or a place above x or next to it, and then
// uses x. In Go, x has an address: after a write of a pointer or a slice above it, it is still the
// old memory. The model must say then that it does not know, and only then. For two
// types, each pair runs again with one more write of v before it takes x.
func TestOldValue(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	all := map[string]op{}
	for _, o := range ops() {
		all[o.text] = o
	}
	pick := func(names ...string) []op {
		var out []op
		for _, n := range names {
			if all[n].run == nil {
				t.Fatalf("no operation %s", n)
			}
			out = append(out, all[n])
		}
		return out
	}
	first := pick("SetZero", "SetNew", "SetMakeSlice 2", "SetBytesOf 6200ff")
	second := pick("CanSet", "IsNil", "Elem", "Field 0", "Index 0", "Len", "Int", "Uint", "String", "IsZero",
		"Interface", "SetInt 127", "SetString 6200ff", "SetZero", "SetNew", "SetMakeSlice 2", "Set")
	types := map[string]bool{"int": true, "*int": true, "**string": true, "[]uint8": true,
		"[]*int": true, "*[2]int": true, "[1][]int": true, "reflect.Embeds": true}
	var in, want, where []string
	var moved []bool
	for _, tr := range trees() {
		if !types[tr.name] {
			continue
		}
		v := reflect.ValueOf(tr.make())
		in = append(in, "T "+typeText(v.Type()), "V "+valueText(v))
		for _, q := range paths(v, "", nil) {
			ps := []string{"e f 4 ", "e f 9 "} // PExp and S
			ws := strings.Fields(q)
			at := ""
			for i := 0; i < len(ws); i++ {
				ps = append(ps, at)
				at += ws[i] + " "
				if ws[i] != "e" {
					i++
					at += ws[i] + " "
				}
			}
			ps = append(ps, q)
			for _, p := range ps {
				for i, o1 := range slices.Concat(first, first[1:]) {
					twice := i >= len(first)
					if twice && tr.name != "*int" && tr.name != "[]uint8" {
						continue
					}
					for _, o2 := range second {
						line := p + "| " + q + "| " + o1.text + " | " + o2.text
						if twice {
							line += " | twice"
						}
						in = append(in, line)
						r := reflect.ValueOf(tr.make())
						res, other := "", false
						func() {
							defer func() {
								if recover() != nil {
									res = "panic"
								}
							}()
							if twice {
								v := walk(r, p)
								o1.run(v, v)
							}
							v, x := walk(r, p), walk(r, q)
							o1.run(v, v)
							other = movedFrom(r, x, q)
							if res = o2.run(x, v); res == "ok" {
								res += " " + valueText(r)
							}
						}()
						want = append(want, res)
						moved = append(moved, other)
						where = append(where, fmt.Sprintf("%s: x := %q; %q.%s; x.%s (twice: %v)", tr.name, q, p, o1.text, o2.text, twice))
					}
				}
			}
		}
	}
	lean := runLean(t, in)
	if len(lean) != len(want) {
		t.Fatalf("Lean printed %d lines, Go %d", len(lean), len(want))
	}
	bad, count := 0, map[string]int{}
	for i := range want {
		ok := lean[i] == want[i]
		switch {
		case lean[i] == outside:
			count[outside]++
			ok = true
		case lean[i] == "old memory":
			count["old memory"]++
			ok = moved[i]
		case moved[i]:
			// The operation does not read the memory, or panics first.
			count["old, but the same"]++
		default:
			count["the same"]++
		}
		if !ok {
			if bad++; bad <= 20 {
				t.Errorf("%s: Go %q, Lean %q, moved %v", where[i], want[i], lean[i], moved[i])
			}
		}
	}
	if bad > 20 {
		t.Errorf("and %d more", bad-20)
	}
	for _, k := range []string{"old memory", "old, but the same", "the same"} {
		if count[k] == 0 {
			t.Errorf("no case of %q in this test", k)
		}
	}
	t.Logf("%d pairs: %v", len(want), count)
}

// movedFrom tells if the path q does not lead to the memory of x any more, where x is from an
// earlier walk of q.
func movedFrom(r, x reflect.Value, q string) (moved bool) {
	defer func() {
		if recover() != nil {
			moved = true // a nil pointer or slice is on the path now
		}
	}()
	y := walk(r, q)
	if !x.IsValid() || !y.IsValid() {
		return x.IsValid() != y.IsValid()
	}
	return x.CanAddr() && x.UnsafeAddr() != y.UnsafeAddr()
}

// checkList checks that the test sees each operation that the model has give a result, and panic.
func checkList(t *testing.T, seen map[string]*[3]int) {
	sum := map[string]*[3]int{}
	for k, c := range seen {
		o := strings.Fields(k)[0]
		if sum[o] == nil {
			sum[o] = new([3]int)
		}
		for i := range c {
			sum[o][i] += c[i]
		}
	}
	never := map[string]bool{"Kind": true, "IsValid": true, "CanAddr": true, "CanSet": true, "String": true}
	for o, c := range sum {
		if c[0] == 0 {
			t.Errorf("%s never gives a result in this test", o)
		}
		if (c[1] == 0) != never[o] {
			t.Errorf("%s panics %d times in this test", o, c[1])
		}
	}
}

func runLean(t *testing.T, in []string) []string {
	file := filepath.Join(t.TempDir(), "ops.txt")
	if err := os.WriteFile(file, []byte(strings.Join(in, "\n")+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", "--run", filepath.Join("spike", "reflect", "reflect_diff.lean"), file)
	cmd.Dir = root
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	got, err := cmd.Output()
	if err != nil {
		t.Fatalf("lean: %v\n%.2000s%s", err, got, stderr.String())
	}
	return strings.Split(strings.TrimSuffix(string(got), "\n"), "\n")
}
