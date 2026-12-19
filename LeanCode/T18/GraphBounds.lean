import T18.GraphBoundsLabels
import T18.GraphBoundsLower
import T18.GraphBoundsBands

/-! Transport the geometric restrictions from a contact drawing to a
specific, checked record of the final queue. -/
noncomputable section
namespace Thomson18.Queue
open scoped RealInnerProductSpace Classical
open Finset


private theorem pair_fits {Y : Configuration} (ha : Admissible Y) (hb : Geometric Y)
    {r : Row} (hr : r ∈ records) (he : Realizes Y r.graph)
    (i j : Label) (h : i < j) :
    ((ends r.box i j).1 : ℝ) ≤ (⟪Y (perm hr i),Y (perm hr j)⟫ + 1)*10^9 ∧
    (⟪Y (perm hr i),Y (perm hr j)⟫ + 1)*10^9 ≤ ((ends r.box i j).2 : ℝ) :=
  have hne := (perm hr).injective.ne h.ne
  have hu := hb.cap _ _ hne
  if h1 : adjacent r.adj i j = true then
    have hl := edge_lower hb ((adjacent_contact hr he i j).mp h1)
    have hu' : (⟪Y (perm hr i),Y (perm hr j)⟫ + 1)*10^9 ≤ ((1744000000:ℕ):ℝ) :=
      by norm_num; linarith only [hu]
    by rw [endpoints hr i j h, common_count hr he, h1,expected,if_pos rfl]; exact ⟨hl,hu'⟩
  else
    have hn : ¬ Contact Y (perm hr i) (perm hr j) := mt (adjacent_contact hr he i j).mpr h1
    have hl := common_lower ha hb.cap (perm hr i) (perm hr j)
    have hu' := nonedge_upper hb hne hn
    by rw [endpoints hr i j h, common_count hr he, sparse_count hr he, expected, if_neg h1]; exact ⟨hl,hu'⟩

theorem fits_record {Y : Configuration} (ha : Admissible Y) (hb : Geometric Y)
    {r : Row} (hr : r ∈ records) (he : Realizes Y r.graph) :
    Fits r.box (Y ∘ perm hr) :=
  pair_fits ha hb hr he

theorem fits_of_graph {Y : Configuration} {g : Nat}
    (ha : Admissible Y) (hb : Geometric Y) (hg : g ∈ queue) (he : Realizes Y g) :
    ∃ r ∈ records, r.graph = g ∧ ∃ σ : Equiv.Perm Label, Fits r.box (Y ∘ σ) :=
  let ⟨r,hr,hg'⟩ := graph_record hg
  ⟨r,hr,hg',perm hr,fits_record ha hb hr (hg'.symm ▸ he)⟩

#print axioms fits_of_graph

end Thomson18.Queue

