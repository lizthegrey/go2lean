// Package deptablevar sets the transport of net/http (issue #1438).
package deptablevar

import "net/http"

// N is a counter.
var N int

type transport struct{}

func (transport) RoundTrip(*http.Request) (*http.Response, error) { N++; return nil, nil }

func init() { http.DefaultTransport = transport{} }
