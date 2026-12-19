import T18.FamilyGroupKernel
import T18.FamilyParallel
import T18.FamilyArithmeticBridge

noncomputable section
namespace Thomson18.Whole.Factor.FamilyGroup
open CAP Queue FamilyCheck FamilyCheck.Parallel
set_option maxHeartbeats 1200000
set_option Elab.async false

theorem lane_result (u : ℕ → ℕ) (X : ℕ) (i j : Vertex) :
    (circuit X u).testBit (position i j) = (u (code X i j)).testBit (position i j) := by
  let p := 18*i.val+j.val
  let w := slot 19 X p
  have h : pick (fun k => X.testBit (k+position i j)) id = pick (w%2^7).testBit id := by
    apply pick_congr
    intro k hk
    rw [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and]
    unfold w
    rw [PriceMatrix.digit_bit _ _ _ _ (by omega),Nat.add_comm k]
    rfl
  have ht : pick (w%2^7).testBit id = slot 4 mapWord (w%2^7) :=
    route_table ⟨_,Nat.mod_lt _ (by decide)⟩
  have hc : code X i j = slot 4 mapWord (w%2^7) :=
    congrArg (slot 4 mapWord) (Nat.and_two_pow_sub_one_eq_mod w 7)
  rw [entry,h,ht,hc]

theorem entry_ok {w T : ℕ} {u : ℕ → ℕ} (hv : allPairs (indexed w u) = true)
    (h : (triangle &&& circuit T u) = triangle)
    (i j : Vertex) (hij : i < j) : allows (masks w) T i j = true := by
  have hp := allPairs_sound hv i j
  simp only [indexed,if_pos hij,Bool.and_eq_true,Nat.beq_eq,bits_one_iff] at hp
  have he := congrArg (fun w : ℕ => w.testBit (position i j)) h
  simp only [Nat.testBit_and,hp.1,Bool.true_and,lane_result] at he
  have ht : code T i j < 16 := slot_lt 4 mapWord _
  have ha := (CAP.Enum.allBelow_iff _ _).mp hp.2 (code T i j) ht
  simpa only [Nat.beq_eq,bits_one_iff,he,if_true,allows] using ha

theorem admits {g w : ℕ} {u : ℕ → ℕ} (hv : allPairs (indexed w u) = true)
    (h : selects u g = true) : InFamily (masks w) g := by
  have f (x : ℕ) (g : ℕ → Bool) : frcN x g = g x := rfl
  apply admitted
  rw [selects,f,Nat.beq_eq] at h
  rw [admitGraph,f]
  unfold allPairs allV
  rw [CAP.Enum.allBelow_iff]
  intro i _
  rw [CAP.Enum.allBelow_iff]
  intro j _
  change (if vertex i < vertex j then
      allows (masks w) (PriceMatrix.table g) (vertex i) (vertex j)
    else true) = true
  by_cases e : vertex i < vertex j
  · exact (if_pos e).trans (entry_ok hv h _ _ e)
  · exact if_neg e

theorem covered {r : Record} (h : Verified r) {g : ℕ} (hg : g ∈ r.keys) : Staged g := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  have hx := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h.eligible i hi)).2).2
  have a := FamilyArithmetic.Core.sound h.arithmetic
  exact shared_staged a.1 a.2 (admits h.columns_ok hx)

theorem all {xs : List Record} (h : Valid xs) {g : ℕ} (hg : g ∈ xs.flatMap Record.keys) : Staged g :=
  let ⟨r,hr,hm⟩ := List.mem_flatMap.mp hg
  covered (h r hr) hm

#print axioms all
end Thomson18.Whole.Factor.FamilyGroup
