// Package hookcallerserr has methods that keep their argument, and calls of the standard library
// that can run them, unlike those of package hookcallers (issues #911 and #1692).
package hookcallerserr

import (
	"database/sql"
	"encoding/json"
	"io"
	"text/template"
)

type box struct{ b []byte }

type id struct{ b []byte }

func (d *id) Scan(src any) error { d.b, _ = src.([]byte); return nil }

func (d *id) UnmarshalJSON(b []byte) error { d.b = b; return nil }

//lean:trusted
func Row(q *box, b []byte) { d := &id{}; new(sql.Row).Scan(&b, d); q.b = d.b }

//lean:trusted
func Convert(q *box, b []byte) { d := &id{}; sql.Scanner(d).Scan(b); q.b = d.b }

//lean:trusted
func Template(q *box, b []byte) {
	d := &id{}
	template.New("t").Execute(io.Discard, []any{d, b})
	q.b = d.b
}

//lean:trusted
func Decode(q *box, b []byte) { d := &id{}; json.Unmarshal(b, d); q.b = d.b }
