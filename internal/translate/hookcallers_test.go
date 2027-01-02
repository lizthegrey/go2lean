package translate

import (
	"go/token"
	"go/types"
	"testing"
)

// TestCallsHook has functions that can run a method of the program with a name, and that cannot
// (issue #1692).
func TestCallsHook(t *testing.T) {
	for _, tc := range []struct {
		path, fn, method string
		want             bool
	}{
		{"io", "ReadFull", "Read", true},
		{"io", "ReadFull", "Scan", false},
		{"io", "ReadFull", "UnmarshalJSON", false},
		{"io", "ReadFull", "XORKeyStream", true}, // of a cipher.StreamReader
		{"fmt", "Fprintf", "Write", true},
		{"fmt", "Fprintf", "Scan", false},
		{"fmt", "Fscan", "Scan", true},
		{"fmt", "Sscanf", "Scan", true},
		{"fmt", "Fscan", "Exec", false},
		{"database/sql", "Exec", "CheckNamedValue", true},
		{"database/sql/driver", "ConvertValue", "Scan", true},
		{"encoding/json", "Unmarshal", "UnmarshalJSON", true},
		{"encoding/json", "Unmarshal", "UnmarshalText", true},
		{"encoding/json", "Unmarshal", "Scan", false},
		{"flag", "Parse", "UnmarshalText", true},
		{"crypto/hmac", "New", "UnmarshalBinary", true},
		{"math/big", "UnmarshalText", "UnmarshalText", true},
		{"reflect", "Call", "Scan", true},
		{"text/template", "Execute", "Scan", true},
		{"net/rpc", "ServeConn", "Exec", true},
		{"example.com/orm", "Load", "Scan", true},
	} {
		fn := types.NewFunc(token.NoPos, types.NewPackage(tc.path, "p"), tc.fn, types.NewSignatureType(nil, nil, nil, nil, nil, false))
		if got := callsHook(fn, tc.method); got != tc.want {
			t.Errorf("callsHook(%s.%s, %s) = %v", tc.path, tc.fn, tc.method, got)
		}
	}
	if !callsHook(nil, "Scan") {
		t.Error("a function that is not known cannot run Scan")
	}
}
