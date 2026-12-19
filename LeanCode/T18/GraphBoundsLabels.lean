import T18.GraphBoundsDefs

/-! Transport both common-neighbour counts through the checked permutation. -/
noncomputable section
namespace Thomson18.Queue
open scoped RealInnerProductSpace Classical
open Finset


theorem adjacent_contact {Y : Configuration} {r : Row}
    (hr : r ∈ records) (he : Realizes Y r.graph) (i j : Label) :
    adjacent r.adj i j = true ↔ Contact Y (perm hr i) (perm hr j) := by
  rw [adj_eq hr, he]

theorem common_count {Y : Configuration} {r : Row}
    (hr : r ∈ records) (he : Realizes Y r.graph) (i j : Label) :
    common r.adj i j = (both Y (perm hr i) (perm hr j)).card :=
  (common_card r.adj i j).trans <| card_equiv (perm hr) fun k => by
    simp only [both, mem_filter, mem_univ, adjacent_contact hr he]

theorem sparse_contact {Y : Configuration} {r : Row}
    (hr : r ∈ records) (he : Realizes Y r.graph) (i j : Label) :
    adjacent r.sparse i j = true ↔ thin Y (perm hr i) (perm hr j) := by
  rw [sparse_iff hr, adjacent_contact hr he, common_count hr he, thin]

theorem sparse_count {Y : Configuration} {r : Row}
    (hr : r ∈ records) (he : Realizes Y r.graph) (i j : Label) :
    common r.sparse i j = (thinBoth Y (perm hr i) (perm hr j)).card :=
  (common_card r.sparse i j).trans <| card_equiv (perm hr) fun k => by
    simp only [thinBoth, mem_filter, mem_univ, sparse_contact hr he]

end Thomson18.Queue

