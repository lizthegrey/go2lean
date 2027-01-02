package outside

import "testing"

type reader struct{}

// Read changes the count: no contract of the package says that it stays the same.
func (reader) Read(b []byte) (int, error) { count = 7; return len(b), nil }

func TestReader(t *testing.T) {
	Reset()
	if err := Fill(reader{}, make([]byte, 2)); err != nil || Count() != 7 {
		t.Fatalf("Fill = %v, Count = %d", err, Count())
	}
	if err := Set(reader{}, make([]byte, 2), 3); err != nil || Count() != 3 {
		t.Fatalf("Set = %v, Count = %d", err, Count())
	}
	if n := Rounds(reader{}, 4); n != 4 || Count() != 4 {
		t.Fatalf("Rounds = %d, Count = %d", n, Count())
	}
}
