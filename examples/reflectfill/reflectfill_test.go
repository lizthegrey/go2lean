package reflectfill

import "testing"

type inner struct{ S string }

type Base struct{ B string }

type word string

type config struct {
	Name   string
	Count  int
	hidden string
	Base
	Word  word
	Inner inner
	Ptr   *string
}

// The fields that Fill writes are those of its contract: each field that can be set and whose kind is
// string, also of a named type. It does not go into a struct.
func TestFill(t *testing.T) {
	p := "p"
	c := config{Name: "n", Count: 3, hidden: "h", Base: Base{"b"}, Word: "w", Inner: inner{"i"}, Ptr: &p}
	if !Fill(&c, "x") {
		t.Fatal("Fill(&c) gives false")
	}
	want := config{Name: "x", Count: 3, hidden: "h", Base: Base{"b"}, Word: "x", Inner: inner{"i"}, Ptr: &p}
	if c != want || p != "p" {
		t.Errorf("got %+v, want %+v", c, want)
	}
	s := "s"
	for _, v := range []any{nil, c, &s, 3, (*config)(nil)} {
		if Fill(v, "y") {
			t.Errorf("Fill(%v) gives true", v)
		}
	}
	if s != "s" || c != want {
		t.Errorf("Fill writes a value that is not a struct behind a pointer: %q, %+v", s, c)
	}
}
