import T18.FactorCheck
import T18.GlobalWholeGrid

/-! Recover the graph6 adjacency, sparse adjacency, common counts and
chord endpoints from a successful whole-graph record. -/
noncomputable section
namespace Thomson18.FactorReplay
open Queue CAP Finset
open scoped Classical

theorem count_common (a : ℕ) (i j : Vertex) : count a i j = common a i j := rfl

variable {g a s : ℕ} (h : matrixOK g a s = true)
include h

theorem graph_eq (i j : Vertex) : adjacent a i j = edge g i j :=
  eq_of_beq (Bool.and_eq_true_iff.mp (allPairs_sound h i j)).1

theorem common_eq (i j : Vertex) : count a i j = (Tree.commonSet g i j).card :=
  (common_card a i j).trans (congrArg Finset.card (Finset.filter_congr
    (fun k _ => by rw [graph_eq h i k, graph_eq h j k])))

theorem sparse_edge_eq (i j : Vertex) : adjacent s i j = true ↔ Tree.sparse g i j :=
  let hh := eq_of_beq (Bool.and_eq_true_iff.mp (allPairs_sound h i j)).2
  by rw [hh,Bool.and_eq_true_iff,graph_eq h, Nat.ble_eq,common_eq h,Tree.sparse]

theorem sparse_count_eq (i j : Vertex) : count s i j = (Tree.sparseSet g i j).card :=
  (common_card s i j).trans (congrArg Finset.card (Finset.filter_congr
    (fun _ _ => and_congr (sparse_edge_eq h _ _) (sparse_edge_eq h _ _))))

omit h in
private theorem kind_exact (e : Bool) (c z : ℕ) (ht : kind e c z < 8) :
    let u := if e then (Tree.edgeD .cuts c,715541752)
      else (Tree.commonD c, Tree.nonedgeD .cuts c z)
    low (kind e c z) = u.2 ∧ up (kind e c z) = u.1 + 1 := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ 4 ≤ c := by omega
  rcases hc with h | h | h | h | h
  all_goals cases e <;> by_cases hz : 2 ≤ z <;>
    simp [kind,Tree.edgeD,Tree.nonedgeD,Tree.commonD,low,up,h,Nat.ble_eq,
      Nat.blt_eq,Nat.beq_eq,hz,show z < 2 ↔ ¬ 2 ≤ z from not_le.symm] at ht ⊢
  all_goals simp [show c ≠ 0 by omega, show c ≠ 1 by omega, show c ≠ 2 by omega,
    show c ≠ 3 by omega] at ht ⊢

theorem class_spec (i j : Vertex) (ht : family a s i j < 8) :
    low (family a s i j) = (Whole.Factor.endpoints g i j).2 ∧
    up (family a s i j) = (Whole.Factor.endpoints g i j).1+1 := by
  simpa only [family, graph_eq h, common_eq h, sparse_count_eq h, Whole.Factor.endpoints] using
    kind_exact (adjacent a i j) (count a i j) (count s i j) ht

theorem checkpoint (i j : Vertex) (ht : family a s i j < 8) (m : ℕ) (hm : m ≤ 16) :
    (Ordered.Fast.knot (low (family a s i j)) (up (family a s i j)) (2*m) : ℤ) =
      Whole.Factor.knot 6 g i j m :=
  let hk := class_spec h i j ht
  by
    simp only [Ordered.Fast.knot, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, hk.1,hk.2,
      Whole.Factor.knot, show Whole.Factor.scale 6 = 2 by rfl, Nat.cast_mul,
      Nat.cast_add,Nat.cast_sub (show 2*m ≤ 32 by omega), Nat.cast_ofNat, Nat.cast_one]
    ring

end Thomson18.FactorReplay

