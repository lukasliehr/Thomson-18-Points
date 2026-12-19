import T18.QueueCheck
import T18.QueueCount

/-! Extracted consequences of the 70-record verification. -/
namespace Thomson18.Queue
open CAP.Enum Finset
noncomputable section

theorem graph_record {g : Nat} (hg : g ∈ queue) :
    ∃ r ∈ records, r.graph = g :=
  List.mem_map.mp (partition.1.symm ▸ hg : g ∈ records.map Row.graph)

theorem checks {r : Row} (hr : r ∈ records) : check r = true :=
  (allList_iff _ _).mp checked r hr

theorem route_ok {r : Row} (hr : r ∈ records) : routed r = true :=
  (allList_iff _ _).mp partition.2.2.2.2.2.2.2.2.2 r hr

def perm {r : Row} (hr : r ∈ records) : Equiv.Perm Label :=
  r.labels.perm (Bool.and_eq_true_iff.mp (checks hr)).1

theorem pair_ok {r : Row} (hr : r ∈ records) (i j : Vertex) : pairOK r i j = true :=
  allPairs_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checks hr)).2).2 i j

theorem adj_eq {r : Row} (hr : r ∈ records) (i j : Vertex) :
    adjacent r.adj i j = edge r.graph (perm hr i) (perm hr j) :=
  eq_of_beq (Bool.and_eq_true_iff.mp (pair_ok hr i j)).1

theorem sparse_iff {r : Row} (hr : r ∈ records) (i j : Vertex) :
    adjacent r.sparse i j = true ↔ adjacent r.adj i j = true ∧ common r.adj i j ≤ 1 :=
  have hh : adjacent r.sparse i j = (adjacent r.adj i j && Nat.ble (common r.adj i j) 1) :=
    eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (pair_ok hr i j)).2).1
  by rw [hh,Bool.and_eq_true_iff,Nat.ble_eq]

theorem degree {r : Row} (hr : r ∈ records) (i : Vertex) :
    let n := (univ.filter fun j => adjacent r.adj i j = true).card
    4 ≤ n ∧ n ≤ 6 :=
  let h := allV_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checks hr)).2).1 i
  by simpa only [Bool.and_eq_true_iff, Nat.ble_eq, degree_card] using h

theorem endpoints {r : Row} (hr : r ∈ records) (i j : Vertex) (h : i < j) :
    ends r.box i j = expected (adjacent r.adj i j) (common r.adj i j)
      (Nat.ble 2 (common r.sparse i j)) :=
  let he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (pair_ok hr i j)).2).2).2
  have ht := Nat.blt_eq.mpr (show i.val < j.val from h)
  by simpa only [ht, if_true, beq_iff_eq] using he

theorem edge_common_le {r : Row} (hr : r ∈ records) {i j : Vertex}
    (h : adjacent r.adj i j = true) : common r.adj i j ≤ 2 :=
  let he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (pair_ok hr i j)).2).2).1
  by simpa only [h, if_true, Nat.ble_eq] using he

end
end Thomson18.Queue
