/-
Proofs of the contracts of package recursion.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.recursion.recursion_gen

open Go2Lean Std.WP

namespace examples.recursion

theorem Gcd.correct_below (bound : Nat) : Gcd.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro a b below
    rw [Gcd]
    try dsimp only
    go_verify [ih]

theorem Gcd.correct : Gcd.spec := fun a b =>
  (Gcd.correct_below (Gcd.measure a b + 1)) a b (Nat.lt_succ_self _)
go_spec Gcd.correct

theorem Sum.correct_below (bound : Nat) : Sum.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro n below
    rw [Sum]
    vcgen [ih]
    all_goals (try go_auto)
    -- 2 * (n + r) = n * (n + 1) from 2 * r = (n - 1) * n, with no overflow.
    case vc4 =>
      rename_i hn _ _ r hr
      go_norm
      have h1 : (n.toInt - 1) * (n.toInt - 1 + 1) = n.toInt * n.toInt - n.toInt := by
        rw [Int.sub_add_cancel, Int.sub_mul, Int.one_mul]
      have h2 : n.toInt * (n.toInt + 1) = n.toInt * n.toInt + n.toInt := by
        rw [Int.mul_add, Int.mul_one]
      have h3 : n.toInt * n.toInt ≤ 1000000 * 1000000 :=
        Int.mul_le_mul hn.2 hn.2 hn.1 (by omega)
      have h4 : 0 ≤ n.toInt * n.toInt := Int.mul_nonneg hn.1 hn.1
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
      omega

theorem Sum.correct : Sum.spec := fun n =>
  (Sum.correct_below (Sum.measure n + 1)) n (Nat.lt_succ_self _)
go_spec Sum.correct

theorem IsEven.correct_below (bound : Nat) : IsEven.specBelow bound ∧ IsOdd.specBelow bound := by
  induction bound with
  | zero =>
    refine ⟨?_, ?_⟩
    all_goals (intros; omega)
  | succ bound ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · -- IsEven
      intro n below
      rw [IsEven]
      try dsimp only
      go_verify [ih1, ih2]
    · -- IsOdd
      intro n below
      rw [IsOdd]
      try dsimp only
      go_verify [ih1, ih2]

theorem IsEven.correct : IsEven.spec := fun n =>
  (IsEven.correct_below (IsEven.measure n + 1)).1 n (Nat.lt_succ_self _)
go_spec IsEven.correct

theorem IsOdd.correct : IsOdd.spec := fun n =>
  (IsEven.correct_below (IsOdd.measure n + 1)).2 n (Nat.lt_succ_self _)
go_spec IsOdd.correct

theorem Search.correct_below (bound : Nat) : Search.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro a x lo hi below
    rw [Search]
    try dsimp only
    go_verify [ih]

theorem Search.correct : Search.spec := fun a x lo hi =>
  (Search.correct_below (Search.measure a x lo hi + 1)) a x lo hi (Nat.lt_succ_self _)
go_spec Search.correct

theorem Fill.correct_below (bound : Nat) : Fill.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro a i v below
    rw [Fill]
    vcgen [ih]
    all_goals try (go_norm <;> omega)
    -- An element from i: the recursive call set it, or it is a[i].
    case vc7 =>
      rename_i hi hne b hset _ hr k hk
      go_norm
      obtain ⟨hsz, hge, hlt⟩ := hr
      by_cases h : k = i.toInt
      · rw [hlt k ⟨by omega, by omega⟩, hset.2, ite_eq_left (by omega)]
      · exact hge k ⟨by omega, hk.2⟩
    -- An element before i: neither the write nor the call changes it.
    case vc8 =>
      rename_i hi hne b hset _ hr k hk
      go_norm
      obtain ⟨hsz, hge, hlt⟩ := hr
      rw [hlt k ⟨hk.1, by omega⟩, hset.2, ite_eq_right (by omega)]

theorem Fill.correct : Fill.spec := fun a i v =>
  (Fill.correct_below (Fill.measure a i v + 1)) a i v (Nat.lt_succ_self _)
go_spec Fill.correct

theorem Node.Last.correct_below (bound : Nat) : Node.Last.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro n below
    rw [Node.Last]
    try dsimp only
    go_verify [ih]

theorem Node.Last.correct : Node.Last.spec := fun n =>
  (Node.Last.correct_below (Node.Last.measure n + 1)) n (Nat.lt_succ_self _)
go_spec Node.Last.correct

theorem Depth.correct_below (bound : Nat) : Depth.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro n below
    rw [Depth]
    try dsimp only
    go_verify [ih]

theorem Depth.correct : Depth.spec := fun n =>
  (Depth.correct_below (Depth.measure n + 1)) n (Nat.lt_succ_self _)
go_spec Depth.correct

theorem Collatz.correct_below (bound : Nat) : Collatz.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro n steps below
    rw [Collatz]
    try dsimp only
    go_verify [ih]

theorem Collatz.correct : Collatz.spec := fun n steps =>
  (Collatz.correct_below (Collatz.measure n steps + 1)) n steps (Nat.lt_succ_self _)
go_spec Collatz.correct

/-- A child of a node of a tree is a tree, and it is lower. -/
theorem Branch.isTree_child (h : Mem) (r : Ref Branch) (c : Option (Ref Branch))
    (ht : Branch.isTree h (some r))
    (hc : c = (h.heapBranch.read r).L ∨ c = (h.heapBranch.read r).R) :
    Branch.isTree h c ∧
      (Heap.at! h c).Height.toInt.toNat < (h.heapBranch.read r).Height.toInt.toNat := by
  obtain ⟨S, hr, hS⟩ := ht
  have hr := hS r (hr r rfl)
  cases c with
  | none =>
    refine ⟨⟨S, by simp, hS⟩, ?_⟩
    have : (default : Branch).Height.toInt = 0 := rfl
    simp only [Heap.at!]
    omega
  | some c =>
    have hc := hr.2 c (by rcases hc with h | h <;> simp [h])
    refine ⟨⟨S, by simpa using hc.1, hS⟩, ?_⟩
    simp only [Heap.at!_some, Mem.store_Branch]
    omega

theorem Branch.Find.correct_below (bound : Nat) : Branch.Find.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro p v h0 below
    refine Heap.recStart (fun h => Branch.Find.eq_def p v h) ?_
    try dsimp only
    simp only [Heap.recur_eq]
    apply Go2Lean.Heap.triple_at
    intro go_pre
    vcgen [ih]
    all_goals go_zeta
    all_goals go_mem
    -- The measure and the precondition of the two recursive calls.
    all_goals try first
      | exact (Branch.isTree_child h0 _ _ go_pre (.inl rfl)).1
      | exact (Branch.isTree_child h0 _ _ go_pre (.inr rfl)).1
      | exact (Branch.isTree_child h0 _ _ go_pre (.inl rfl)).2
      | exact (Branch.isTree_child h0 _ _ go_pre (.inr rfl)).2
    all_goals go_vcs

theorem Branch.Find.correct : Branch.Find.spec := fun p v h0 =>
  (Branch.Find.correct_below (Branch.Find.measure p v h0 + 1)) p v h0 (Nat.lt_succ_self _)
go_spec Branch.Find.correct

theorem FindNew.correct : FindNew.spec := by
  intro a b v
  intro h0
  apply Go2Lean.Heap.triple_at
  intro go_pre
  vcgen [FindNew]
  all_goals go_zeta
  all_goals go_mem
  -- The set of the two new nodes.
  case vc1 =>
    refine ⟨fun r => r.addr = h0.heapBranch.next ∨ r.addr = h0.heapBranch.next + 1, ?_, ?_⟩
    · intro r h
      simp at h
      simp [← h]
    · intro r h
      have h2 : (2 : Int64).toInt = 2 := rfl
      have h1 : (1 : Int64).toInt = 1 := rfl
      rcases h with h | h <;> simp_all
  all_goals go_vcs
go_spec FindNew.correct

theorem Insert.correct_below (bound : Nat) : Insert.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro p v d h0 below
    refine Heap.recStart (fun h => Insert.eq_def p v d h) ?_
    try dsimp only
    simp only [Heap.recur_eq]
    go_verify_heap [ih]

theorem Insert.correct : Insert.spec := fun p v d h0 =>
  (Insert.correct_below (Insert.measure p v d h0 + 1)) p v d h0 (Nat.lt_succ_self _)
go_spec Insert.correct

theorem Ping.correct_below (bound : Nat) : Ping.specBelow bound ∧ Pong.specBelow bound := by
  induction bound with
  | zero =>
    refine ⟨?_, ?_⟩
    all_goals (intros; omega)
  | succ bound ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · -- Ping
      intro n h0 below
      refine Heap.recStart (fun h => Ping.eq_def n h) ?_
      try dsimp only
      simp only [Heap.recur_eq]
      go_verify_heap [ih1, ih2]
    · -- Pong
      intro n h0 below
      refine Heap.recStart (fun h => Pong.eq_def n h) ?_
      try dsimp only
      simp only [Heap.recur_eq]
      go_verify_heap [ih1, ih2]

theorem Ping.correct : Ping.spec := fun n h0 =>
  (Ping.correct_below (Ping.measure n h0 + 1)).1 n h0 (Nat.lt_succ_self _)
go_spec Ping.correct

theorem Pong.correct : Pong.spec := fun n h0 =>
  (Ping.correct_below (Pong.measure n h0 + 1)).2 n h0 (Nat.lt_succ_self _)
go_spec Pong.correct

end examples.recursion
