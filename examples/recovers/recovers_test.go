package recovers

import (
	"errors"
	"testing"
)

func TestRecovers(t *testing.T) {
	dst := make([]byte, 3)
	if n, err := Copy(dst, []byte("abc")); n != 3 || err != nil || string(dst) != "abc" {
		t.Errorf("Copy = %d, %v, %q", n, err, dst)
	}
	if n, err := Copy(dst, []byte("abcd")); n != 0 || !errors.Is(err, ErrShort) {
		t.Errorf("Copy of 4 bytes = %d, %v", n, err)
	}
	room := make([]byte, 3, 10)
	if err := Write(room, 1, []byte("ab")); err != nil || string(room[1:]) != "ab" {
		t.Errorf("Write = %v, %q", err, room)
	}
	if err := Write(room, 2, []byte("ab")); !errors.Is(err, ErrShort) {
		t.Errorf("Write past the length = %v", err)
	}
	if v, err := Index([]int{4, 5}, 1); v != 5 || err != nil {
		t.Errorf("Index = %d, %v", v, err)
	}
	if v, err := Index([]int{4, 5}, -1); v != 0 || !errors.Is(err, ErrShort) {
		t.Errorf("Index of -1 = %d, %v", v, err)
	}
	if v, err := Div(7, 2); v != 3 || err != nil {
		t.Errorf("Div = %d, %v", v, err)
	}
	if v, err := Div(7, 0); v != 0 || err == nil {
		t.Errorf("Div by 0 = %d, %v", v, err)
	}
	if got := First([]int{6}); got != 6 {
		t.Errorf("First = %d", got)
	}
	if got := First(nil); got != 0 {
		t.Errorf("First of nil = %d", got)
	}
	if err := Plain(); err != nil {
		t.Errorf("Plain = %v", err)
	}
}
