// Package app uses functions of the package lib that need not return (issue #1855).
package app

import "panicorderpkg/lib"

//lean:on_panic true
func Call(s []int) int { return s[0] + lib.Stop() }

//lean:on_panic true
func Reaches(s []int) int { return lib.First(s) }

//lean:on_panic true
func Accepted(s []int) int { return s[0] + lib.One() }

//lean:on_panic true
func Trusted(s []int) int { return s[0] + lib.Trusted(1) }

//lean:requires false
func wrap() int { return lib.Stop() }

//lean:on_panic true
func Wrapped(s []int) int { return s[0] + wrap() }
