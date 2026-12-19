import T18.FamilyBase
import T18.FamilyMembers
import T18.PriceMatrix

/-! A single accepted dual yields a proof for each actual graph in its
family. The endpoint code is recovered from the low seven bits of the
packed common-neighbour/degree matrix. -/
noncomputable section
namespace Thomson18.Whole.Factor.FamilyCheck
open CAP Queue FamilyArithmetic
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

def value (c : ℕ) (e z : Bool) :=
  c + (32*(if e then 1 else 0) + 64*(if z then 1 else 0))

theorem lookup : ∀ c : Fin 19, ∀ e z : Bool,
    let k := classify (value c.val e z)
    k < 15 → (if e then (_root_.Thomson18.Tree.edgeD .cuts c.val,715541752)
      else (Tree.commonD c.val, Tree.nonedgeD .cuts c.val (if z then 2 else 0))) = familyEnds k :=
  by decide +kernel

theorem erase_degree (d x : ℕ) :
    classify (294912 + 128*d + x) = classify x := by
  change slot 4 mapWord ((294912+128*d+x) &&& (2^7-1)) = slot 4 mapWord (x &&& (2^7-1))
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  exact congrArg (slot 4 mapWord) (by norm_num; omega)

theorem joint (g : ℕ) (i j : Vertex) :
    Cover.joint (PriceScan.graph g) i j = (Tree.commonSet g i j).card :=
  by
    unfold Cover.joint Tree.commonSet
    apply congrArg Finset.card
    ext k
    rw [Finset.mem_filter, Finset.mem_filter] <;> rfl

theorem sparse_count (g : ℕ) (i j : Vertex) :
    Cover.joint (Cover.sparse (PriceScan.graph g)) i j = (Tree.sparseSet g i j).card := by
  unfold Cover.joint
  unfold Tree.sparseSet
  apply congrArg Finset.card
  ext k
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [Cover.sparse,joint,Tree.sparse,PriceScan.graph]

theorem classification (g : ℕ) (i j : Vertex) :
    code (PriceMatrix.table g) i j =
      classify (value (Tree.commonSet g i j).card (edge g i j)
        (Nat.ble 2 (Tree.sparseSet g i j).card)) := by
  let a := PriceMatrix.graph g
  let s := PriceCore.thin a
  have hm : PriceScan.correct g ⟨a,s⟩ = true := PriceScan.Fast.masks_ok g
  have hc : PriceCore.cnt a i.val j.val = (Tree.commonSet g i j).card := by
    change PriceScan.count a i j = _
    rw [PriceScan.count_card,PriceScan.full_eq hm,joint]
  have hz : PriceCore.cnt s i.val j.val = (Tree.sparseSet g i j).card := by
    change PriceScan.count s i j = _
    rw [PriceScan.count_card,PriceScan.thin_eq hm,sparse_count]
  have he : PriceCore.bit a i.val j.val = if edge g i j then 1 else 0 := by
    change PriceScan.Fast.bit a i.val j.val = _
    rw [PriceScan.Fast.bit_spec,show adjacent a i j = edge g i j from Wires.unpacked g i j]
  change classify (slot 19 (PriceMatrix.table g) (18*i.val+j.val)) = _
  have tab := PriceMatrix.table_slot g i j
  dsimp only at tab
  rw [tab]
  change classify (294912 + 128 * (PriceCore.dv a i.val + PriceCore.dv a j.val) + PriceCore.cnt a i.val j.val + (32 * PriceCore.bit a i.val j.val + 64 * (if Nat.ble 2 (PriceCore.cnt s i.val j.val) then 1 else 0))) = _
  rw [hc,hz,he]
  rw [Nat.add_assoc (294912 + 128 * _) (Tree.commonSet g i j).card,erase_degree]
  rfl

theorem endpoints_of {g : ℕ} {i j : Vertex} (h : code (PriceMatrix.table g) i j < 15) :
    endpoints g i j = familyEnds (code (PriceMatrix.table g) i j) := by
  rw [classification] at h ⊢
  have hc : (Tree.commonSet g i j).card < 19 :=
    Nat.lt_succ_of_le (by simpa [Label] using Finset.card_le_univ (Tree.commonSet g i j))
  have he := lookup ⟨_,hc⟩ (edge g i j) (Nat.ble 2 (Tree.sparseSet g i j).card) h
  have hs (c z : ℕ) : Tree.nonedgeD .cuts c (if Nat.ble 2 z then 2 else 0) =
      Tree.nonedgeD .cuts c z := by
    by_cases hz : 2 ≤ z <;> simp [Tree.nonedgeD,Nat.ble_eq,hz]
  simpa only [endpoints,hs] using he

theorem admitted {m : ℕ → ℕ} {g : ℕ} (h : admitGraph m g = true) : InFamily m g := by
  have force (x : ℕ) (f : ℕ → Bool) : frcN x f = f x := rfl
  rw [admitGraph,force] at h
  intro i j hij
  have he := allPairs_sound h i j
  simp only [if_pos hij,allows,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,bits_one_iff] at he
  exact ⟨_,he.1,he.2,endpoints_of he.1⟩

theorem member {g : ℕ} (hg : g ∈ keys) : InFamily masks g := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (show g ∈ indices.map (fun j => Whole.key block j) from hg)
  exact admitted (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (paid i hi)).2).2

theorem family {w : ℕ} {pay : Label → Label → ℤ} (hw : w < capacity 5)
    (h : Bounds masks w pay) : ∀ g ∈ keys, Staged g :=
  fun _ hg => shared_staged hw h (member hg)

#print axioms admitted
#print axioms family
end Thomson18.Whole.Factor.FamilyCheck
