// Package tablevar runs the transport of package deptablevar (issue #1438).
package tablevar

import (
	"net/http"

	_ "example.com/fmtcross/deptablevar"
)

//lean:trusted
func Get() { http.Get("http://a") }
