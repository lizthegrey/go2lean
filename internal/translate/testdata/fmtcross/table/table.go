// Package table runs the functions of package deptable that are in a table of the library
// (issue #1438).
package table

import (
	"expvar"
	"net/http"

	"example.com/fmtcross/deptable"
)

//lean:trusted
func Get() { _ = expvar.Get("deptable").String() }

//lean:trusted
func Text() { deptable.Text() }

//lean:trusted
func Serve() { http.DefaultServeMux.ServeHTTP(nil, nil) }

// Client is accepted.
//
//lean:trusted
func Client() { http.Get("http://a") }
