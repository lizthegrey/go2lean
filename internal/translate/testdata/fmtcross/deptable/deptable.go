// Package deptable puts functions that change its state in tables of the library (issue #1438).
package deptable

import (
	"expvar"
	"net/http"
)

// N is a counter.
var N int

func inc() any { N++; return N }

func init() { expvar.Publish("deptable", expvar.Func(inc)) }

// Handle adds a handler.
func Handle() { http.HandleFunc("/", func(http.ResponseWriter, *http.Request) { N++ }) }

// Text runs inc.
func Text() string { return expvar.Get("deptable").String() }
