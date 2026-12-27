// Package trustedasmdecl has contracts on functions with no body: the same as
// a //lean:trusted function that calls the assembly.
package trustedasmdecl

import "sync"

var pool sync.Pool

type table struct {
	table [16]uint16
	n     int
}

// block writes dst and table, and keeps neither.
//
//lean:trusted
//lean:requires table != nil
//lean:ensures table != nil && len(dst) == len(old(dst))
//lean:ensures 0 <= n && n <= len(dst)
//go:noescape
func block(src, dst []byte, table *[16]uint16) (n int)

// clean writes dst.
//
//lean:trusted
//lean:ensures len(dst) == len(old(dst))
//go:noescape
func clean(dst []byte)

// Compress calls both.
//
//lean:requires t != nil
//lean:ensures t != nil && t.n == result && result <= len(dst)
func (t *table) Compress(src, dst []byte) int {
	clean(dst)
	t.n = block(src, dst, &t.table)
	return t.n
}

// cleanAsm and cleanAsm_ have the names that go2lean gives to the assembly of clean.
//
//lean:ensures result == 1
func cleanAsm() int { return 1 }

//lean:ensures result == 2
func cleanAsm_() int { return cleanAsm() + 1 }
