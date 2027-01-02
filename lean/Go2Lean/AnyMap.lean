/-
A map with an `any` key, `map[any]V` (issue #340).

Go compares two keys by their dynamic types and values, and panics for a key that
cannot be hashed (a slice, a map or a function in it). `GoAny` does not have all that Go
compares: a `list` does not say if it is an array or a slice, an `err` and a `ptr` have no
address, and a NaN is not equal to itself.

So a key of the model is an `AnyKey`: a `GoAny` that is *plain*, for which equality in the
model is that of Go. A map is an `AnyMap V`: a `GoMap AnyKey V`, or `other`, a map of Go that
has a key that is not plain, such as one that a caller gives. An operation with such a key, and
each operation on `other`, stops with `GoError.otherKey`. No contract permits that, also not
one with `//lean:may_panic`. So a proof shows that each key is plain and that the map is not
`other`, and it says nothing of another run. The model never makes an `other` itself.
-/
import Go2Lean.Any
import Go2Lean.Map
import Go2Lean.Slices

open Std.WP

namespace Go2Lean

/-- The values with an equality that is that of Go: nil, a bool, an integer, a string, and
a value of a named type with only such fields. -/
@[simp, go_simp] def GoAny.plain : GoAny → Bool
  | .nil | .bool _ | .int _ | .int8 _ | .int16 _ | .int32 _ | .int64 _
  | .uint _ | .uint8 _ | .uint16 _ | .uint32 _ | .uint64 _ | .uintptr _ | .string _ => true
  | .named _ fs => plains fs
  | .float64 _ | .float32 _ | .err _ | .list _ | .ptr _ => false
where
  /-- Each value of a list is plain. -/
  @[simp, go_simp] plains : List GoAny → Bool
    | [] => true
    | v :: vs => v.plain && plains vs

/-- If two plain values are equal. It is false for each other value. -/
@[simp, go_simp] def GoAny.same : GoAny → GoAny → Bool
  | .nil, .nil => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .int8 a, .int8 b => a == b
  | .int16 a, .int16 b => a == b
  | .int32 a, .int32 b => a == b
  | .int64 a, .int64 b => a == b
  | .uint a, .uint b => a == b
  | .uint8 a, .uint8 b => a == b
  | .uint16 a, .uint16 b => a == b
  | .uint32 a, .uint32 b => a == b
  | .uint64 a, .uint64 b => a == b
  | .uintptr a, .uintptr b => a == b
  | .string a, .string b => a == b
  | .named n fs, .named m gs => n == m && sames fs gs
  | _, _ => false
where
  /-- Two lists are equal, value by value. -/
  @[simp, go_simp] sames : List GoAny → List GoAny → Bool
    | [], [] => true
    | a :: as, b :: bs => a.same b && sames as bs
    | _, _ => false

mutual
theorem GoAny.eq_of_same : ∀ a b : GoAny, a.same b = true → a = b
  | a, b, h => by
    cases a <;> cases b <;> simp_all [GoAny.same]
    exact GoAny.eq_of_sames _ _ h.2
theorem GoAny.eq_of_sames : ∀ as bs : List GoAny, GoAny.same.sames as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [GoAny.same.sames] at h
  | _ :: _, [], h => by simp [GoAny.same.sames] at h
  | a :: as, b :: bs, h => by
    simp only [GoAny.same.sames, Bool.and_eq_true] at h
    rw [GoAny.eq_of_same a b h.1, GoAny.eq_of_sames as bs h.2]
end

mutual
theorem GoAny.same_self : ∀ a : GoAny, a.plain = true → a.same a = true
  | a, h => by
    cases a <;> simp_all [GoAny.same]
    exact GoAny.sames_self _ h
theorem GoAny.sames_self : ∀ as : List GoAny, GoAny.plain.plains as = true → GoAny.same.sames as as = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [GoAny.plain.plains, Bool.and_eq_true] at h
    simp [GoAny.same.sames, GoAny.same_self a h.1, GoAny.sames_self as h.2]
end

/-- A key of a `map[any]V`. -/
structure AnyKey where
  val : GoAny
  plain : val.plain = true

namespace AnyKey

@[ext] theorem ext {a b : AnyKey} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

instance : DecidableEq AnyKey := fun a b =>
  if h : a.val.same b.val = true then .isTrue (ext (GoAny.eq_of_same _ _ h))
  else .isFalse fun e => h (e ▸ GoAny.same_self _ a.plain)

instance : Inhabited AnyKey := ⟨⟨.nil, rfl⟩⟩

instance : Repr AnyKey := ⟨fun k n => reprPrec k.val n⟩

@[simp, go_simp] theorem mk_eq_iff (a b : GoAny) (ha : a.plain = true) (hb : b.plain = true) :
    ((⟨a, ha⟩ : AnyKey) = ⟨b, hb⟩) = (a = b) := by simp

end AnyKey

/-- The key of a map for the value `x`. For a value that is not plain the model does not know
what Go does (a panic, or a key with an address), so it stops, and no contract permits it. -/
def GoAny.key (x : GoAny) : GoM AnyKey :=
  if h : x.plain = true then pure ⟨x, h⟩ else throw .otherKey

@[spec] theorem GoAny.key_spec (x : GoAny) :
    ⦃ x.plain = true ⦄ x.key ⦃ fun k => k.val = x ⦄ := by
  vcgen [GoAny.key]
  case vc1 h hn => exact hn h

/-! The trust in `AnyMap` needs these facts: a change that breaks one must not build. -/

/-- No `//lean:may_panic` permits the stop. -/
theorem GoError.not_mayPanic_otherKey : ¬ GoError.mayPanic .otherKey := id

/-- An error is not plain: Go compares the addresses of two values of `errors.New`. -/
theorem GoAny.not_plain_err (e : Err) : (GoAny.err e).plain = false := rfl

/-- A slice in a field is not plain, also a nil one: Go panics for the key `S{}` of
`type S struct{ s []int }`. -/
theorem GoAny.not_plain_list (type : String) (vs : List GoAny) :
    (GoAny.named type [.list vs]).plain = false := rfl

/-- Two types with the same underlying value give two keys. -/
theorem GoAny.same_types (a b : String) (h : a ≠ b) (fs gs : List GoAny) :
    (GoAny.named a fs).same (.named b gs) = false := by simp [GoAny.same, h]

/-- A Go map `map[any]V`. -/
inductive AnyMap (V : Type) where
  | known (m : GoMap AnyKey V)
  /-- The map has a key that is not plain. Nothing more is known of it. -/
  | other

namespace AnyMap

variable {V : Type}

/-- The Go zero value is a nil map. -/
instance : Inhabited (AnyMap V) := ⟨.known default⟩

instance [Repr V] : Repr (AnyMap V) where
  reprPrec
    | .known m, n => reprPrec m n
    | .other, _ => "other"

/-- The entries of the map, if it has only plain keys. Each operation starts with it. -/
def get (m : AnyMap V) : GoM (GoMap AnyKey V) :=
  match m with
  | .known m => pure m
  | .other => throw .otherKey

@[spec] theorem get_spec (m : AnyMap V) :
    ⦃ m ≠ .other ⦄ m.get ⦃ fun r => m = .known r ⦄ := by
  cases m with
  | known m => vcgen [get]
  | other => vcgen [get]; exact absurd rfl ‹_›

/-- Go `make(map[any]V)`. -/
def make : AnyMap V := .known GoMap.make

@[simp, go_simp] theorem make_eq : (make : AnyMap V) = .known GoMap.make := rfl

@[simp, go_simp] theorem default_eq : (default : AnyMap V) = .known default := rfl

/-- Go `m == nil`. -/
def isNil (m : AnyMap V) : GoM Bool := return !(← m.get).live

/-- Go `len(m)`. -/
def len (m : AnyMap V) : GoM GoInt := return (← m.get).len

/-- Go `m[k]`. -/
def find [Inhabited V] (m : AnyMap V) (k : GoAny) : GoM V := do
  let k ← k.key
  return (← m.get).find k

/-- Go `v, ok := m[k]`. -/
def find? [Inhabited V] (m : AnyMap V) (k : GoAny) : GoM (V × Bool) := do
  let k ← k.key
  let m ← m.get
  return (m.find k, m.has k)

/-- Go `m[k] = v`. -/
def insert (m : AnyMap V) (k : GoAny) (v : V) : GoM (AnyMap V) := do
  let k ← k.key
  return .known (← (← m.get).insert k v)

/-- Go `delete(m, k)`. -/
def erase (m : AnyMap V) (k : GoAny) : GoM (AnyMap V) := do
  let k ← k.key
  return .known ((← m.get).erase k)

/-- A literal `map[any]V{k1: v1, …}`. -/
def ofList (l : List (GoAny × V)) : GoM (AnyMap V) := l.foldlM (fun m (k, v) => m.insert k v) make

/-- The start of a `range` loop: see `GoMap.rangeSlice`. -/
def rangeSlice (m : AnyMap V) : GoIO (Slice (GoAny × V)) := do
  let m ← m.get
  let s ← m.rangeSlice
  return ⟨s.data.map fun (k, v) => (k.val, v), by simpa using s.size_lt⟩

/-! What a contract and a proof say of a map. For `other` each one is a value that no proof
knows: a definite one, such as `none`, would make a contract true for the wrong reason. -/

/-- The value of a key in a map with a key that is not plain: the model does not know it. -/
opaque unknownLook {V : Type} (k : GoAny) : Option V

/-- The number of entries of a map with a key that is not plain. -/
opaque unknownSize : Nat

/-- If a map with a key that is not plain is not nil: it is not, but no proof needs that. -/
opaque unknownLive : Bool

/-- The value of the key `k`, or `none`. It is not known if the map is `other`. -/
def look (m : AnyMap V) (k : GoAny) : Option V :=
  match m with
  | .known g => if h : k.plain = true then g.get? ⟨k, h⟩ else none
  | .other => unknownLook k

/-- The number of entries, as a `Nat`. -/
def size : AnyMap V → Nat
  | .known g => g.size
  | .other => unknownSize

/-- `false` for a nil map. -/
def live : AnyMap V → Bool
  | .known g => g.live
  | .other => unknownLive

theorem look_known (g : GoMap AnyKey V) (k : GoAny) (h : k.plain = true) :
    (AnyMap.known g).look k = g.get? ⟨k, h⟩ := by simp [look, h]

/-- A map that is not `other` has only plain keys. -/
theorem look_not_plain (g : GoMap AnyKey V) (k : GoAny) (h : ¬ k.plain = true) :
    (AnyMap.known g).look k = none := by simp [look, h]

@[simp, go_simp] theorem look_make (k : GoAny) : (AnyMap.known (GoMap.make : GoMap AnyKey V)).look k = none := by
  by_cases h : k.plain = true
  · rw [look_known _ k h]; rfl
  · exact look_not_plain _ k h
@[simp, go_simp] theorem look_nil (k : GoAny) : (AnyMap.known (default : GoMap AnyKey V)).look k = none := by
  by_cases h : k.plain = true
  · rw [look_known _ k h]; rfl
  · exact look_not_plain _ k h
@[simp, go_simp] theorem size_make : (AnyMap.known (GoMap.make : GoMap AnyKey V)).size = 0 := rfl
@[simp, go_simp] theorem size_nil : (AnyMap.known (default : GoMap AnyKey V)).size = 0 := rfl
@[simp, go_simp] theorem live_make : (AnyMap.known (GoMap.make : GoMap AnyKey V)).live = true := rfl
@[simp, go_simp] theorem live_nil : (AnyMap.known (default : GoMap AnyKey V)).live = false := rfl

/-! The specifications: each needs a map that is not `other`, and a plain key. -/

@[spec] theorem isNil_spec (m : AnyMap V) :
    ⦃ m ≠ .other ⦄ m.isNil ⦃ fun r => r = !m.live ⦄ := by
  apply Std.triple_of
  intro h
  cases m with
  | known g => exact ⟨_, rfl, rfl⟩
  | other => exact absurd rfl h

@[spec] theorem len_spec (m : AnyMap V) :
    ⦃ m ≠ .other ⦄ m.len ⦃ fun r => r.toInt = (m.size : Int) ⦄ := by
  apply Std.triple_of
  intro h
  cases m with
  | known g => exact ⟨_, rfl, GoMap.toInt_len g⟩
  | other => exact absurd rfl h

@[spec] theorem find_spec [Inhabited V] (m : AnyMap V) (k : GoAny) :
    ⦃ m ≠ .other ∧ k.plain = true ⦄ m.find k ⦃ fun r => r = (m.look k).getD default ⦄ := by
  apply Std.triple_of
  rintro ⟨h, hk⟩
  cases m with
  | known g => exact ⟨g.find ⟨k, hk⟩, by simp [find, GoAny.key, hk, get], by rw [look_known g k hk]; rfl⟩
  | other => exact absurd rfl h

@[spec] theorem find?_spec [Inhabited V] (m : AnyMap V) (k : GoAny) :
    ⦃ m ≠ .other ∧ k.plain = true ⦄ m.find? k
    ⦃ fun r => r = ((m.look k).getD default, (m.look k).isSome) ⦄ := by
  apply Std.triple_of
  rintro ⟨h, hk⟩
  cases m with
  | known g =>
    exact ⟨(g.find ⟨k, hk⟩, g.has ⟨k, hk⟩), by simp [find?, GoAny.key, hk, get], by rw [look_known g k hk]; rfl⟩
  | other => exact absurd rfl h

/-- `m[k] = v` needs a map that is not nil too. -/
@[spec] theorem insert_spec (m : AnyMap V) (k : GoAny) (v : V) :
    ⦃ m ≠ .other ∧ k.plain = true ∧ m.live = true ∧ m.size + 1 < 2 ^ 63 ⦄ m.insert k v
    ⦃ fun r => r ≠ .other ∧ r.live = true ∧ r.look k = some v ∧
        (∀ j, j ≠ k → r.look j = m.look j) ∧
        r.size = if (m.look k).isSome = true then m.size else m.size + 1 ⦄ := by
  apply Std.triple_of
  rintro ⟨h, hk, hl, hs⟩
  cases m with
  | other => exact absurd rfl h
  | known g =>
    simp only [live, size] at hl hs
    have hc : g.canPut ⟨k, hk⟩ := ⟨hl, .inr hs⟩
    refine ⟨.known (g.put ⟨k, hk⟩ v), by simp [insert, GoAny.key, hk, get, GoMap.insert, hl, hs],
      nofun, GoMap.live_put _ _ _ hc, ?_, ?_, ?_⟩
    · rw [look_known _ k hk, GoMap.get?_put _ _ _ _ hc]; simp
    · intro j hj
      by_cases h : j.plain = true
      · rw [look_known _ j h, look_known _ j h, GoMap.get?_put _ _ _ _ hc, ite_eq_right (by simpa using hj)]
      · rw [look_not_plain _ j h, look_not_plain _ j h]
    · rw [look_known _ k hk]; exact GoMap.size_put _ _ _ hc

@[spec] theorem erase_spec (m : AnyMap V) (k : GoAny) :
    ⦃ m ≠ .other ∧ k.plain = true ⦄ m.erase k
    ⦃ fun r => r ≠ .other ∧ r.live = m.live ∧ r.look k = none ∧
        (∀ j, j ≠ k → r.look j = m.look j) ∧
        r.size = if (m.look k).isSome = true then m.size - 1 else m.size ⦄ := by
  apply Std.triple_of
  rintro ⟨h, hk⟩
  cases m with
  | other => exact absurd rfl h
  | known g =>
    refine ⟨.known (g.erase ⟨k, hk⟩), by simp [erase, GoAny.key, hk, get], nofun, rfl, ?_, ?_, ?_⟩
    · rw [look_known _ k hk, GoMap.get?_erase]; simp
    · intro j hj
      by_cases h : j.plain = true
      · rw [look_known _ j h, look_known _ j h, GoMap.get?_erase, ite_eq_right (by simpa using hj)]
      · rw [look_not_plain _ j h, look_not_plain _ j h]
    · rw [look_known _ k hk]; exact GoMap.size_erase _ _

/-- The entries of a `range` loop: each entry of the map once, in an order that is not known. -/
@[spec] theorem rangeSlice_spec (m : AnyMap V) :
    ⦃ fun _ => m ≠ .other ⦄ m.rangeSlice
    ⦃ fun r _ => ∃ g, m = .known g ∧ r.size = g.size ∧
        r.data.toList.Perm (g.entries.map fun (k, v) => (k.val, v)) ⦄ := by
  vcgen [rangeSlice]
  case vc1 h =>
    refine ⟨_, rfl, by simpa using h.1, ?_⟩
    simpa using h.2.map fun x => (x.1.val, x.2)

/-- The value of the key `j` in a literal with the entries `l`: the last one, as Go sets them in
order. -/
@[simp, go_simp] def last (l : List (GoAny × V)) (j : GoAny) (none? : Option V) : Option V :=
  match l with
  | [] => none?
  | (k, v) :: l => last l j (if k.same j = true then some v else none?)

/-- The map of a literal, if each key is plain. -/
@[spec] theorem ofList_spec (l : List (GoAny × V)) :
    ⦃ (l.all fun e => e.1.plain) = true ∧ l.length < 2 ^ 63 ⦄ ofList l
    ⦃ fun r => r ≠ .other ∧ r.live = true ∧ (∀ j, r.look j = last l j none) ∧ r.size ≤ l.length ⦄ := by
  apply Std.triple_of
  rintro ⟨hp, hs⟩
  suffices h : ∀ (l : List (GoAny × V)) (g : GoMap AnyKey V), g.live = true →
      g.size + l.length < 2 ^ 63 → (∀ e ∈ l, e.1.plain = true) →
      ∃ g' : GoMap AnyKey V, l.foldlM (fun m (k, v) => m.insert k v) (.known g) =
          (pure (.known g') : GoM (AnyMap V)) ∧ g'.live = true ∧
        (∀ j, (AnyMap.known g').look j = last l j ((AnyMap.known g).look j)) ∧
        g'.size ≤ g.size + l.length by
    obtain ⟨g', h1, h2, h3, h4⟩ := h l GoMap.make rfl (by simpa using hs) (List.all_eq_true.mp hp)
    exact ⟨_, h1, nofun, h2, fun j => by rw [h3, look_make], by simpa [size] using h4⟩
  intro l
  induction l with
  | nil => intro g hl _ _; exact ⟨g, rfl, hl, fun _ => rfl, Nat.le_refl _⟩
  | cons e l ih =>
    intro g hl hs hp
    obtain ⟨k, v⟩ := e
    have hk : k.plain = true := hp (k, v) (by simp)
    simp only [List.length_cons] at hs
    have hc : g.canPut ⟨k, hk⟩ := ⟨hl, .inr (by omega)⟩
    have hi : (AnyMap.known g).insert k v = pure (.known (g.put ⟨k, hk⟩ v)) := by
      have : g.size + 1 < 2 ^ 63 := by omega
      simp [insert, GoAny.key, hk, get, GoMap.insert, hl, this]
    have hz : (g.put ⟨k, hk⟩ v).size ≤ g.size + 1 := by
      rw [GoMap.size_put _ _ _ hc]; split <;> omega
    obtain ⟨g', h1, h2, h3, h4⟩ := ih (g.put ⟨k, hk⟩ v) (GoMap.live_put _ _ _ hc) (by omega)
      (fun e he => hp e (by simp [he]))
    refine ⟨g', by simp only [List.foldlM_cons, hi, pure_bind, h1], h2, fun j => ?_, by
      simp only [List.length_cons]; omega⟩
    rw [h3, last]
    congr 1
    by_cases h : j.plain = true
    · rw [look_known _ j h, look_known _ j h, GoMap.get?_put _ _ _ _ hc]
      by_cases e : j = k
      · subst e; simp [GoAny.same_self _ h]
      · have : k.same j = false := by
          rw [Bool.eq_false_iff]; exact fun h' => e (GoAny.eq_of_same _ _ h').symm
        simp [e, this]
    · have : k.same j = false := by
        rw [Bool.eq_false_iff]; exact fun h' => h (GoAny.eq_of_same _ _ h' ▸ hk)
      rw [look_not_plain _ j h, look_not_plain _ j h, this]; simp

end AnyMap

end Go2Lean
