// Package lib has interfaces for the package app.
package lib

type T interface{ M() int }

type U interface{ T }

// V has no call of a method.
type V interface{ T }

type A struct{ N int }

func (a A) M() int { return a.N }

func NilT() T { return nil }

func NilU() U { return nil }

func OneU() U { return A{1} }

func OneV() V { return A{1} }

//lean:may_panic
func UseT(t T) int { return t.M() }

//lean:may_panic
func UseU(u U) int { return u.M() }
