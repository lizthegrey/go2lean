package anykeys

import "testing"

func TestAnyKeys(t *testing.T) {
	if Put("a") != 7 || Types(1) != 12 || Literal(1) != 5 || Delete(1) != 0 || Use("a") != 1 {
		t.Error("a result is not that of the contract")
	}
	if Get(map[any]int{int64(1): 2}, 1) != 0 {
		t.Error("an int and an int64 are one key")
	}
	if Port(map[any]int{"port": 80}) != 80 {
		t.Error("Port does not read the key")
	}
}
