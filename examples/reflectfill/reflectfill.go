// Package reflectfill writes the fields of a struct of its caller through reflect.
package reflectfill

import "reflect"

// fields is the number of the fields of the struct v.
//
//lean:def v.fields.length
func fields(v reflect.Value) int { return v.NumField() }

// filled says that each of the first n fields of v that the program can set and whose kind is string
// has the text, and that each other field is as it was.
//
//lean:def ∀ k : Nat, k < v.fields.length →
//lean:def   (v.field k).at h.reflect =
//lean:def     if (k : Int) < n.toInt ∧ (v.field k).CanSet = true ∧ (v.field k).Kind = .string
//lean:def     then some (.string text) else (v.field k).at h0.reflect
func filled(v reflect.Value, n int, text string) bool { return true }

// isStruct says that v is a struct in the value of the caller.
//
//lean:def v.ok h.reflect ∧ v.Kind = .struct
func isStruct(v reflect.Value) bool { return v.Kind() == reflect.Struct }

// all is filled for all fields.
//
//lean:def ∀ k : Nat, k < v.fields.length →
//lean:def   (v.field k).at h.reflect =
//lean:def     if (v.field k).CanSet = true ∧ (v.field k).Kind = .string
//lean:def     then some (.string text) else (v.field k).at h0.reflect
func all(v reflect.Value, text string) bool { return true }

// set is all for the struct that spec points to.
//
//lean:def all h h0 (spec.elem h0.reflect) text
func set(spec any, text string) bool { return true }

// toStruct says that spec is a pointer to a struct, and not nil.
//
//lean:def spec.Kind = .ptr ∧ (spec.elem h.reflect).Kind = .struct
func toStruct(spec any) bool { return true }

// same says that nothing in the value of the caller changes.
//
//lean:def h.reflect = h0.reflect
func same() bool { return true }

// Fill sets each string field of the struct that spec points to.
//
//lean:ensures result == old(toStruct(spec))
//lean:ensures result ==> set(spec, text)
//lean:ensures !result ==> same()
func Fill(spec any, text string) bool {
	v := reflect.ValueOf(spec)
	if v.Kind() != reflect.Ptr {
		return false
	}
	v = v.Elem()
	if v.Kind() != reflect.Struct {
		return false
	}
	return fill(v, text)
}

//lean:requires isStruct(v)
//lean:ensures result && all(v, text)
func fill(v reflect.Value, text string) bool {
	//lean:invariant 0 <= i && i <= fields(v) && filled(v, i, text)
	//lean:invariant ended() ==> i == fields(v)
	//lean:decreases fields(v) - i
	for i := 0; i < v.NumField(); i++ {
		f := v.Field(i)
		if f.CanSet() && f.Kind() == reflect.String {
			f.SetString(text)
		}
	}
	return true
}
