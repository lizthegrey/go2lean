// Package heapnamefield has a type of a slice whose method the library calls with the field
// of a node (issue #1095).
package heapnamefield

import "encoding/json"

type L []byte

func (l L) MarshalJSON() ([]byte, error) { kept = l; return nil, nil }

var kept []byte

//lean:heap
type P struct{ L L }

//lean:trusted
//lean:ensures true
func field(p *P) int { json.Marshal(p); return len(kept) }
