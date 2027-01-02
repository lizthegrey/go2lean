/-
The input of TestCheckContracts: contracts and constants with the name of a
proof (issue #1300). The check must report each contract in a namespace that
starts with `bad`, and no other one.
-/
namespace Contracts

abbrev ok_plain.spec : Prop := ∀ n : Nat, n = n
theorem ok_plain.correct : ok_plain.spec := fun _ => rfl

/-! The statement of a proof can be the contract with its definition unfolded. -/

abbrev ok_unfolded.spec : Prop := ∀ n : Nat, n = n
theorem ok_unfolded.correct (n : Nat) : n = n := rfl

abbrev ok_levels.spec.{u} : Prop := ∀ (α : Type u) (a : α), a = a
theorem ok_levels.correct.{v} : ok_levels.spec.{v} := fun _ _ => rfl

abbrev bad_none.spec : Prop := 1 = 2

abbrev bad_other.spec : Prop := 1 = 2
theorem bad_other.correct : True := trivial

abbrev bad_def.spec : Prop := 1 = 2
def bad_def.correct : bad_def.spec := sorry

abbrev bad_axiom.spec : Prop := 1 = 2
axiom bad_axiom.correct : bad_axiom.spec

abbrev bad_opaque.spec : Prop := 1 = 2
@[reducible] def bad_opaque.witness : Nonempty bad_opaque.spec := sorry
opaque bad_opaque.correct : bad_opaque.spec := Classical.choice bad_opaque.witness

/-! A proof for one universe only is not a proof of the contract. -/

abbrev bad_levels.spec.{u} : Prop := ∀ (α : Type u) (a : α), a = a
theorem bad_levels.correct : bad_levels.spec.{0} := fun _ _ => rfl

end Contracts

/-! Lean takes a name with a part that starts with `_` as one of its own. The
functions `_f` and the package in the directory `2fa` have such names. -/

namespace _2fa

abbrev F.spec : Prop := 1 = 2
theorem F.correct : F.spec := sorry

end _2fa
