/-
Proofs of the contracts of package graph.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.graph.graph_gen

open Go2Lean Std.WP

namespace examples.graph

theorem Node.Add.correct : Node.Add.spec := by
  intro n label m
  intro h0
  apply Go2Lean.Heap.triple_at
  intro go_pre
  vcgen [Node.Add]
  all_goals go_zeta
  all_goals go_mem
  -- The new edge is the last element.
  case vc3 =>
    rename_i r h
    have last := h.2 (h0.heapNode.read r).edges.data.size
    simp_all [Node.last, Go2Lean.Heap.at!]
  all_goals go_vcs
go_spec Node.Add.correct

theorem New.correct : New.spec := by
  intro h0
  go_verify_heap [New]
go_spec New.correct

theorem SetVal.correct : SetVal.spec := by
  intro n m v
  intro h0
  go_verify_heap [SetVal]
go_spec SetVal.correct

end examples.graph
