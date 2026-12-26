// Package keeper keeps what it gets.
package keeper

var kept any

func Keep(x any) { kept = x }

func Kept() any { return kept }
