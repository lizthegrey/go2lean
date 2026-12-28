// Package leanimportreject has //lean:import lines that are errors.
//
//lean:import
//lean:import Spec Chunk
//lean:import Spec axiom bad.trusted : False
//lean:import Spec.
//lean:import Spec--x
//lean:import examples.abs.abs_gen
//lean:import examples.abs.abs_proofs
//lean:import «Evil_gen»
//lean:requires true
package leanimportreject

//lean:import Late

// F has an import in the comment of a function.
//
//lean:import InFunc
func F() {}
