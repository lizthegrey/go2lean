package translate

import (
	"go/token"
	"go/types"
	"reflect"
	"testing"
	"unsafe"
)

// Two parts of a value that differ in one field have two keys: with one key, the check of pairs
// would drop one of them, and with it a name that shares memory (issue #1973). A new field
// fails here until the key has it, or skip says why not.
func TestShareKeys(t *testing.T) {
	skip := map[string]string{"sharePlace.known": "where a table has the place"}
	differ(t, sharePlace{}, func(p sharePlace) any { return p.key() }, skip)
	differ(t, shareLeaf{}, func(l shareLeaf) any { return l.key() }, skip)
	differ(t, sharePair{}, func(p sharePair) any { return p.key() }, skip)
	differ(t, shareMove{}, func(m shareMove) any { return m.key() }, skip)
}

// differ changes each field of v, one at a time, and each field of a place in it.
func differ[T any](t *testing.T, v T, key func(T) any, skip map[string]string) {
	t.Helper()
	places := []sharePlace{{v: types.NewVar(token.NoPos, nil, "v", types.Typ[types.Int])}, {path: []string{"s[0]"}}}
	n := reflect.TypeOf(v).NumField()
	for i := range n {
		f := reflect.TypeOf(v).Field(i)
		name := reflect.TypeOf(v).Name() + "." + f.Name
		if skip[name] != "" {
			continue
		}
		var others []any
		switch f.Type {
		case reflect.TypeOf(sharePlace{}):
			others = []any{places[0], places[1]}
		case reflect.TypeOf(places[0].v):
			others = []any{places[0].v}
		case reflect.TypeOf(places[1].path):
			others = []any{places[1].path, []string{"s[0]", ".a"}}
		case reflect.TypeOf(true):
			others = []any{true}
		case reflect.TypeOf(0):
			others = []any{1}
		case reflect.TypeOf(""):
			others = []any{"x"}
		default:
			t.Fatalf("%s: no other value of the type %s", name, f.Type)
		}
		for _, o := range others {
			w := v
			// The fields are not exported, so reflect sets them only through their address.
			field := reflect.ValueOf(&w).Elem().Field(i)
			reflect.NewAt(f.Type, unsafe.Pointer(field.UnsafeAddr())).Elem().Set(reflect.ValueOf(o))
			if key(v) == key(w) {
				t.Errorf("%s: a change of it to %v gives the same key", name, o)
			}
		}
	}
}

// Two equal leaves stay, and a third one goes. A relation stays once.
func TestShareUnique(t *testing.T) {
	l, m := shareLeaf{dst: []string{"s[]"}}, shareLeaf{dst: []string{"s[]"}, old: true}
	r, q := sharePair{exact: true}, sharePair{}
	got := shareVal{leaves: []shareLeaf{l, l, l, m}, rels: []sharePair{r, r, q}}.unique()
	if want := (shareVal{leaves: []shareLeaf{l, l, m}, rels: []sharePair{r, q}}); !reflect.DeepEqual(got, want) {
		t.Errorf("got %+v, want %+v", got, want)
	}
}
