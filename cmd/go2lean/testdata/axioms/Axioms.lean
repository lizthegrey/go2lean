/-
The input of TestCheckAxioms: theorems that reach an axiom that is not
permitted, each in a way that a check of many theorems at once can miss. The
name of each theorem that the check must report starts with `bad`.
-/
namespace Axioms

axiom extra : 1 = 1

/-! Theorems with nothing to report, which reach the same constants as the others. -/

def shared (n : Nat) : Nat := n + 1
theorem ok_shared : shared 1 = 2 := rfl
theorem ok_propext (a b : Prop) (h : a ↔ b) : a = b := propext h
theorem ok_em (p : Prop) : p ∨ ¬p := Classical.em p

/-! Two theorems that reach the axiom by the same lemma: the walk of the first
must not hide the second. -/

theorem bad_lemma : 1 = 1 := extra
theorem bad_first : 1 = 1 ∧ shared 1 = 2 := ⟨bad_lemma, ok_shared⟩
theorem bad_second : shared 1 = 2 ∧ 1 = 1 := ⟨ok_shared, bad_lemma⟩

theorem bad_sorry : shared 1 = 3 := sorry
theorem bad_uses_sorry : shared 1 = 3 ∨ False := .inl bad_sorry

/-! An inductive type and its constructors use each other, and only the type of
one constructor has the axiom. -/

inductive Cycle : Type
  | plain : Cycle
  | leaf : (h : 1 = 1) → h = extra → Cycle

theorem bad_type (c : Cycle) : c = c := rfl
theorem bad_plain : Cycle.plain = Cycle.plain := rfl
theorem bad_leaf (h : 1 = 1) (e : h = extra) : Cycle.leaf h e = Cycle.leaf h e := rfl

/-! The axiom in a statement only, in an opaque constant, and in a definition. -/

theorem bad_statement (h : extra = extra) : True := (fun _ => trivial) h
opaque hidden : 1 = 1 := extra
theorem bad_opaque : 1 = 1 := hidden
def viaDef : 1 = 1 := extra
theorem bad_def : 1 = 1 := viaDef

/-! A trusted contract is permitted in a module that go2lean made (Axioms_gen in
the test), but it does not permit the axiom next to it. -/

def F.spec : Prop := shared 2 = 3
axiom F.trusted : F.spec
theorem ok_trusted : shared 2 = 3 := F.trusted
theorem bad_trusted : shared 2 = 3 ∧ 1 = 1 := ⟨F.trusted, extra⟩

/-! A contract with no proof. -/

def G.spec : Prop := True

end Axioms
