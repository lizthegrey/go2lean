/-
Go slices, with value semantics.

In M0 to M2 a slice is a value: an array. The translator rejects Go code where
two slices share memory and the sharing is visible (issue #3). Stage C
(issue #5) adds shared backing arrays.

A Go length is an `int`, so it is less than 2^63. `Slice` keeps that fact.
-/
import Go2Lean.Monad
import Go2Lean.Int

open Std.WP

namespace Go2Lean

/-- A Go slice `[]α`. -/
structure Slice (α : Type) where
  data : Array α
  size_lt : data.size < 2 ^ 63

namespace Slice

variable {α : Type}

instance [Repr α] : Repr (Slice α) := ⟨fun a n => reprPrec a.data n⟩

instance [DecidableEq α] : DecidableEq (Slice α) := fun a b =>
  if h : a.data = b.data then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro e; subst e; exact h rfl)

/-- The slice of an array in a struct: a struct that contains itself through a slice has the
array, as Lean permits no `Slice` there. Each such array is the `data` of a slice, so it is not
too long, and `ofArray_data` gives that slice. -/
def ofArray (a : Array α) : Slice α := if h : a.size < 2 ^ 63 then ⟨a, h⟩ else ⟨#[], by simp⟩

@[simp, go_simp] theorem ofArray_data (s : Slice α) : ofArray s.data = s := by
  simp [ofArray, s.size_lt]

private theorem le_sum_of_mem (l : List Nat) (x : Nat) (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with h | h
    · omega
    · have := ih h; omega

/-- A part of a sum over the elements of an array is not more than the sum: the nodes of a tree
with the children in a slice (`T.chainLength`). `grind` uses it. -/
theorem ofArray_le_sum [Inhabited α] (a : Array α) (f : α → Nat) (i : Nat)
    (h : i < (ofArray a).data.size) : f (ofArray a).data[i]! ≤ (a.map f).sum := by
  unfold ofArray at h ⊢
  split at h
  · rename_i hs
    simp only [hs, dite_true] at h ⊢
    rw [getElem!_pos a i h]
    have := le_sum_of_mem (a.map f).toList (f a[i]) (by simp; exact ⟨a[i], by simp, rfl⟩)
    rw [Array.sum_toList] at this
    exact this
  · simp at h

/-- `ofArray_le_sum` for a slice of the nodes themselves, and not of pointers to them. -/
theorem ofArray_le_sum_some [Inhabited α] (a : Array α) (f : Option α → Nat) (i : Nat)
    (h : i < (ofArray a).data.size) : f (some (ofArray a).data[i]!) ≤ (a.map (f ∘ some)).sum :=
  ofArray_le_sum a (f ∘ some) i h

/-- An element of the array behind a pointer is smaller than the pointer: the definition of
`T.chainLength` ends. -/
theorem sizeOf_lt_of_mem_getD [SizeOf α] {o : Option (Array α)} {x : α} (h : x ∈ o.getD #[]) :
    sizeOf x < sizeOf o := by
  cases o with
  | none => simp at h
  | some a =>
    have := Array.sizeOf_lt_of_mem (as := a) h
    simp only [Option.some.sizeOf_spec]
    omega

/-- `ofArray_le_sum` for a pointer to the slice (`kids *[]*T`), which gives the slice `s`. -/
theorem ofArray_le_sum_ptr [Inhabited α] (a : Option (Array α)) (s : Slice α) (f : α → Nat)
    (i : Nat) (hs : a.map ofArray = some s) (h : i < s.data.size) :
    f s.data[i]! ≤ ((a.getD #[]).map f).sum := by
  cases a with
  | none => simp at hs
  | some a =>
    simp only [Option.map_some, Option.some.injEq] at hs
    subst hs
    exact ofArray_le_sum a f i h

/-- `ofArray_le_sum_ptr` for a slice of the nodes themselves. -/
theorem ofArray_le_sum_ptr_some [Inhabited α] (a : Option (Array α)) (s : Slice α)
    (f : Option α → Nat) (i : Nat) (hs : a.map ofArray = some s) (h : i < s.data.size) :
    f (some s.data[i]!) ≤ ((a.getD #[]).map (f ∘ some)).sum :=
  ofArray_le_sum_ptr a s (f ∘ some) i hs h

grind_pattern ofArray_le_sum => (ofArray a).data[i]!, (a.map f).sum
grind_pattern ofArray_le_sum_ptr => a.map ofArray, s.data[i]!, ((a.getD #[]).map f).sum
grind_pattern ofArray_le_sum_some => (ofArray a).data[i]!, (a.map (f ∘ some)).sum

/-- The Go zero value of a slice type is an empty (nil) slice. -/
instance : Inhabited (Slice α) := ⟨⟨#[], by simp⟩⟩

@[simp, go_simp] theorem default_data_size : (default : Slice α).data.size = 0 := rfl

@[simp, go_simp] theorem ofArray_empty : ofArray (#[] : Array α) = default := by
  simp [ofArray, default]

/-- Prove what the length of a literal is, or a bound of it, without counting the
elements of a `List.replicate` in it (issue #338). -/
macro "literal_length" : tactic => `(tactic|
  ((repeat rewrite [List.length_append])
   (repeat rewrite [List.length_replicate])
   decide +kernel))

/-- Make a slice from a list. For tests and examples. -/
def ofList (l : List α) (h : l.length < 2 ^ 63 := by
    first
      -- With no evaluation of the list: it can have thousands of elements.
      | (rw [List.length_replicate]; decide)
      | (rewrite [List.length_append]; literal_length)
      | decide +kernel
      | decide
      | simp) : Slice α :=
  ⟨l.toArray, by simpa using h⟩

/-- The length of a slice literal. It is not a `simp` lemma, as a literal can have thousands
of elements. `go_heap_cases` uses it. -/
theorem ofList_data_size (l : List α) (h : l.length < 2 ^ 63) :
    (ofList l h).data.size = l.length := by
  simp [ofList]

/-- Element `i` of a slice literal, in the form that `cons_getElem!` reads. Not a `simp` lemma,
as `ofList_data_size`: `go_literal` uses it. -/
theorem ofList_getElem! [Inhabited α] (l : List α) (h : l.length < 2 ^ 63) (i : Nat) :
    (ofList l h).data[i]! = l[i - 0]! := by
  simp [ofList]

/-- `ofList_getElem!` for an index that `simp` knows to be in range. -/
theorem ofList_getElem (l : List α) (h : l.length < 2 ^ 63) (i : Nat)
    (hi : i < (ofList l h).data.size) :
    (ofList l h).data[i] = l[i]'(by simpa [ofList] using hi) := by
  simp [ofList]

/-- Element `i - k` of a list with a first element. With `k` the conditions for a literal are
`i ≤ 0`, `i ≤ 1`, …, and not a subtraction for each element before it. -/
theorem cons_getElem! [Inhabited α] (a : α) (l : List α) (i k : Nat) :
    (a :: l)[i - k]! = if i ≤ k then a else l[i - (k + 1)]! := by
  by_cases h : i ≤ k
  · have : i - k = 0 := by omega
    simp [h, this]
  · obtain ⟨m, hm⟩ : ∃ m, i - k = m + 1 := ⟨i - k - 1, by omega⟩
    have : i - (k + 1) = m := by omega
    simp [h, hm, this]

/-- A literal of `n` equal elements, as `[n]T{}` and `make([]T, n)` of constants
translate it, has `n` elements. -/
@[simp, go_simp] theorem ofList_replicate_data_size (n : Nat) (a : α)
    (h : (List.replicate n a).length < 2 ^ 63) :
    (ofList (List.replicate n a) h).data.size = n := by
  simp [ofList]

/-- Each element of a literal of `n` equal elements. -/
@[go_simp] theorem ofList_replicate_getElem! [Inhabited α] (n : Nat) (a : α)
    (h : (List.replicate n a).length < 2 ^ 63) (i : Nat) :
    (ofList (List.replicate n a) h).data[i]! = if i < n then a else default := by
  simp only [ofList, List.toArray_replicate, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_replicate]
  split <;> rfl

/-- A literal with a long run of elements that have no value, as
`[n]T{0: a, 9000: b}`, is the lists of its parts (issue #338). -/
@[go_simp] theorem ofList_append_data_size (a b : List α)
    (h : (a ++ b).length < 2 ^ 63) :
    (ofList (a ++ b) h).data.size = a.length + b.length := by
  simp [ofList]

@[go_simp] theorem ofList_append_getElem! [Inhabited α] (a b : List α)
    (h : (a ++ b).length < 2 ^ 63) (i : Nat) :
    (ofList (a ++ b) h).data[i]! = if i < a.length then a[i]! else b[i - a.length]! := by
  simp only [ofList, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem!_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

@[go_simp] theorem replicate_getElem! [Inhabited α] (n : Nat) (a : α) (i : Nat) :
    (List.replicate n a)[i]! = if i < n then a else default := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- An empty literal `[]T{}` has no elements. -/
@[simp, go_simp] theorem ofList_nil_data_size (h : ([] : List α).length < 2 ^ 63) :
    (ofList ([] : List α) h).data.size = 0 := rfl

/-- The number of elements, as a `Nat`. Specifications use this. -/
abbrev size (a : Slice α) : Nat := a.data.size

@[go_simp] theorem size_eq (a : Slice α) : a.size = a.data.size := rfl

/-- Element `i` of the slice, for specifications. `Inhabited α` is the Go zero value. -/
abbrev at! [Inhabited α] (a : Slice α) (i : Nat) : α := a.data[i]!

/-- Go `len(a)`. -/
def len (a : Slice α) : GoInt := Int64.ofNat a.data.size

@[simp, go_simp] theorem toInt_len (a : Slice α) : a.len.toInt = a.size := by
  have := a.size_lt
  simp only [len, Int64.toInt_ofNat', Int64.size]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Go `a[i]`. It panics if `i` is not in range. -/
def get [Inhabited α] (a : Slice α) (i : GoInt) : GoM α :=
  if 0 ≤ i.toInt ∧ i.toInt < a.size then pure (a.at! i.toInt.toNat)
  else throw (.panic "index out of range")

@[spec] theorem get_spec [Inhabited α] (a : Slice α) (i : GoInt) :
    ⦃ 0 ≤ i.toInt ∧ i.toInt < a.size ⦄ a.get i ⦃ fun r => r = a.at! i.toInt.toNat ⦄ := by
  vcgen [get]
  contradiction

/-- Go `a[i] = v`. It panics if `i` is not in range. A slice is a value in this
model: the translator rejects code where another slice shares the memory. -/
def set [Inhabited α] (a : Slice α) (i : GoInt) (v : α) : GoM (Slice α) :=
  if 0 ≤ i.toInt ∧ i.toInt < a.size then
    pure ⟨a.data.setIfInBounds i.toInt.toNat v, by simp [a.size_lt]⟩
  else throw (.panic "index out of range")

theorem getElem!_swap' [Inhabited α] (a : Array α) (i j k : Nat) (hi : i < a.size)
    (hj : j < a.size) :
    (a.swap i j hi hj)[k]! = if k = i then a[j]! else if k = j then a[i]! else a[k]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_swap,
    Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj]
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> subst_vars <;> simp_all [eq_comm]

theorem getElem!_setIfInBounds' [Inhabited α] (a : Array α) (i k : Nat) (v : α) (h : i < a.size) :
    (a.setIfInBounds i v)[k]! = if k = i then v else a[k]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hk : k = i
  · subst hk; simp [h]
  · simp [hk, Ne.symm hk]

theorem getElem!_replicate' [Inhabited α] (n k : Nat) :
    (Array.replicate n (default : α))[k]! = default := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem getElem!_push' [Inhabited α] (a : Array α) (v : α) (k : Nat) :
    (a.push v)[k]! = if k = a.size then v else a[k]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> simp_all

@[spec] theorem set_spec [Inhabited α] (a : Slice α) (i : GoInt) (v : α) :
    ⦃ 0 ≤ i.toInt ∧ i.toInt < a.size ⦄ a.set i v
    ⦃ fun r => r.size = a.size ∧ ∀ k : Nat, r.at! k = if k = i.toInt.toNat then v else a.at! k ⦄ := by
  vcgen [set]
  case vc1 => simp
  case vc2 k =>
    exact getElem!_setIfInBounds' a.data i.toInt.toNat k v
      (by simp only [natCast_eq_cast] at *; omega)
  case vc3 => contradiction

/-- Go `a[i], a[j] = a[j], a[i]`. It panics if `i` or `j` is not in range.
The result is a permutation of `a`. -/
def swap [Inhabited α] (a : Slice α) (i j : GoInt) : GoM (Slice α) :=
  if h : (0 ≤ i.toInt ∧ i.toInt < a.size) ∧ (0 ≤ j.toInt ∧ j.toInt < a.size) then
    pure ⟨a.data.swap i.toInt.toNat j.toInt.toNat
      (by simp only [size] at h; omega) (by simp only [size] at h; omega), by simp [a.size_lt]⟩
  else throw (.panic "index out of range")

@[spec] theorem swap_spec [Inhabited α] (a : Slice α) (i j : GoInt) :
    ⦃ (0 ≤ i.toInt ∧ i.toInt < a.size) ∧ (0 ≤ j.toInt ∧ j.toInt < a.size) ⦄ a.swap i j
    ⦃ fun r => r.size = a.size ∧
        (∀ k : Nat, r.at! k = if k = i.toInt.toNat then a.at! j.toInt.toNat
          else if k = j.toInt.toNat then a.at! i.toInt.toNat else a.at! k) ∧
        r.data.toList.Perm a.data.toList ⦄ := by
  vcgen [swap]
  all_goals first
    | contradiction
    | (simp; done)
    | exact (Array.swap_perm _ _).toList
    | (rename_i k; rw [getElem!_swap'])

/-- Go `make([]T, n)`. It panics if `n` is negative. -/
def make [Inhabited α] (n : GoInt) : GoM (Slice α) :=
  if h : 0 ≤ n.toInt then
    pure ⟨Array.replicate n.toInt.toNat default, by
      simp only [Array.size_replicate]; have := n.toInt_lt; omega⟩
  else throw (.panic "makeslice: len out of range")

@[spec] theorem make_spec [Inhabited α] (n : GoInt) :
    ⦃ 0 ≤ n.toInt ⦄ (make n : GoM (Slice α))
    ⦃ fun r => (r.size : Int) = n.toInt ∧ ∀ k : Nat, r.at! k = default ⦄ := by
  vcgen [make]
  all_goals first
    | contradiction
    | (rw [Array.size_replicate]; exact Int.toNat_of_nonneg ‹_›)
    | (rename_i k; exact getElem!_replicate' (α := α) _ _)

/-- Go `make([]T, n, c)`. The model has no capacity, so it checks the
arguments, as Go does, and then ignores `c`: it panics if `n` is negative or
`c` is less than `n`. -/
def makeCap [Inhabited α] (n c : GoInt) : GoM (Slice α) :=
  if 0 ≤ n.toInt then
    if n.toInt ≤ c.toInt then make n
    else throw (.panic "makeslice: cap out of range")
  else throw (.panic "makeslice: len out of range")

@[spec] theorem makeCap_spec [Inhabited α] (n c : GoInt) :
    ⦃ 0 ≤ n.toInt ∧ n.toInt ≤ c.toInt ⦄ (makeCap n c : GoM (Slice α))
    ⦃ fun r => (r.size : Int) = n.toInt ∧ ∀ k : Nat, r.at! k = default ⦄ := by
  vcgen [makeCap]
  all_goals first
    | contradiction
    | omega
    | assumption

/-- Go `a = append(a, v)`, where the result goes back to the same variable.
A real program runs out of memory before the length reaches 2^63 - 1;
the model panics there. -/
def push (a : Slice α) (v : α) : GoM (Slice α) :=
  if h : a.size + 1 < 2 ^ 63 then pure ⟨a.data.push v, by simpa using h⟩
  else throw (.panic "out of memory")

@[spec] theorem push_spec [Inhabited α] (a : Slice α) (v : α) :
    ⦃ a.size + 1 < 2 ^ 63 ⦄ a.push v
    ⦃ fun r => r.size = a.size + 1 ∧ ∀ k : Nat, r.at! k = if k = a.size then v else a.at! k ⦄ := by
  vcgen [push]
  all_goals first
    | contradiction
    | (simp; done)
    | (rename_i k; exact getElem!_push' _ _ _)

theorem getElem!_append' [Inhabited α] (a b : Array α) (k : Nat) :
    (a ++ b)[k]! = if k < a.size then a[k]! else b[k - a.size]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split <;> rfl

/-- Go `a = append(a, b...)`, where the result goes back to the same
variable: the elements of `b` after the elements of `a`. `b` is read before
the write, as Go does, so `b` can be `a`. The model panics at 2^63, as
`push` does. -/
def pushAll (a b : Slice α) : GoM (Slice α) :=
  if h : a.size + b.size < 2 ^ 63 then pure ⟨a.data ++ b.data, by simpa using h⟩
  else throw (.panic "out of memory")

@[spec] theorem pushAll_spec [Inhabited α] (a b : Slice α) :
    ⦃ a.size + b.size < 2 ^ 63 ⦄ a.pushAll b
    ⦃ fun r => r.size = a.size + b.size ∧
        ∀ k : Nat, r.at! k = if k < a.size then a.at! k else b.at! (k - a.size) ⦄ := by
  vcgen [pushAll]
  all_goals first
    | contradiction
    | (simp; done)
    | (rename_i k; exact getElem!_append' _ _ _)

/-- `a.pushAll b` is the array of `a` and then the array of `b`, when it does
not panic. -/
theorem pushAll_eq (a b : Slice α) (h : a.size + b.size < 2 ^ 63) :
    a.pushAll b = pure ⟨a.data ++ b.data, by simpa using h⟩ := by
  simp [pushAll, h]

end Slice

/-- Whether an empty slice is nil, at a tick of the world: Go has two empty slices, nil
and one that is not nil (`[]int{}`, `make([]int, 0)`), and the model has one. -/
opaque emptyIsNil : Nat → Bool := fun k => placeholderAt "emptyIsNil" k fun _ => true

/-- Go `s == nil`, where the code does not show which one an empty `s` is (a parameter,
a field, an element: issue #948). A slice with an element is not nil. An empty one is nil
or not, by an input: each comparison has a new value, which a proof does not know, so
what it shows holds for both. -/
def Std.sliceIsNil {α : Type} (s : Slice α) : GoIO Bool := do
  let k ← World.fresh
  return s.size == 0 && emptyIsNil k

@[spec] theorem Std.sliceIsNil_spec {α : Type} (s : Slice α) :
    ⦃ fun _ => True ⦄ Std.sliceIsNil s ⦃ fun r _ => r = true → s.size = 0 ⦄ := by
  vcgen [Std.sliceIsNil, World.fresh]
  simp_all

/-- Whether the first elements of two slices have the same address, at a tick of the
world: the model has no addresses. -/
opaque firstsAreSame : Nat → Bool := fun k => placeholderAt "firstsAreSame" k fun _ => true

/-- The slice `s` of Go `&s[0]`: an empty one panics. -/
def Slice.withFirst {α : Type} (s : Slice α) : GoM (Slice α) :=
  if 0 < s.size then pure s else throw (.panic "index out of range")

@[spec] theorem Slice.withFirst_spec {α : Type} (s : Slice α) :
    ⦃ 0 < s.size ⦄ s.withFirst ⦃ fun r => r = s ⦄ := by
  vcgen [Slice.withFirst]
  contradiction

/-- Go `&a[0] == &b[0]`, for two slices of values with an equality. The model does not
know the addresses, so the result is an input: each comparison has a new value, which a
proof does not know. It is false if the slices differ at an index that both have,
because two slices that start at the same address have the same elements there. -/
def Std.sameFirst {α : Type} [Inhabited α] [DecidableEq α] (a b : Slice α) : GoIO Bool := do
  let k ← World.fresh
  return (List.range (min a.size b.size)).all (fun i => decide (a.at! i = b.at! i)) &&
    firstsAreSame k

@[spec] theorem Std.sameFirst_spec {α : Type} [Inhabited α] [DecidableEq α] (a b : Slice α) :
    ⦃ fun _ => True ⦄ Std.sameFirst a b
    ⦃ fun r _ => r = true → ∀ i : Nat, i < a.size → i < b.size → a.at! i = b.at! i ⦄ := by
  vcgen [Std.sameFirst, World.fresh]
  rename_i h i ha hb
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.1 i (Nat.lt_min.2 ⟨ha, hb⟩)

end Go2Lean
