import T18.FrontierForest
import T18.DrawingEmbedSparse
import T18.DeleteForestPrefix

/-! The completed deletion prefix can be consumed as a list segment.
No membership search through that prefix is needed for later keys. -/
noncomputable section
namespace Thomson18.Generation.Resume
open Deletion
set_option Elab.async false

theorem prefix_empty : Forest.Prefix.rest = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp only [Forest.Prefix.rest,Forest.Front3072.rest,Forest.Front2048.rest,
    List.length_append,Forest.Front2048.left,Forest.Front3072.left,Forest.Prefix.left,
    zero_add]

def Later (xs : List Whole.Block) :=
  ∃ tail : List Graph,
    Priority.Sparse.Tail (Forest.Prefix.keys ++ tail) ∧
    Refine.Walks xs (Forest.Trial.remaining tail)

theorem prefix_route {xs : List Whole.Block} (h : Later xs) : Cover.Traversal xs := by
  obtain ⟨tail,levels,stops⟩ := h
  apply Forest.Prefix.traversal (tail := tail) (Priority.Sparse.generate levels)
  rw [prefix_empty,List.nil_append]
  exact stops

def Open (xs : List Whole.Block) :=
  ForestTail 16 Through16.frontier xs ∨ Later xs

theorem assemble {xs : List Whole.Block} (h : Open xs) : Cover.Traversal xs :=
  h.elim (forest_cover (by decide) (by decide) Through16.reached) prefix_route

#print axioms prefix_empty
#print axioms prefix_route
#print axioms assemble
end Thomson18.Generation.Resume
