import T18.PriceBatch
import T18.PriceMatrixRows

/-! Verified score calculation from the compact matrix. Prove the finite
sum and Boolean implications uniformly before substituting graph words. -/
noncomputable section
namespace Thomson18.PriceBatch.Proof
open Whole Queue CAP CAP.Enum
set_option Elab.async false
set_option maxHeartbeats 180000

theorem force {α : Type} (x : ℕ) (f : ℕ → α) : frcN x f = f x := rfl

theorem degree_le {g : ℕ} (h : degrees g = true) (i : Vertex) :
    4 ≤ PriceCore.dv (PriceMatrix.graph g) i.val := by
  unfold degrees at h
  rw [force] at h
  exact Nat.ble_eq.mp ((allBelow_iff _ _).mp h i.val i.isLt)

theorem row_sum (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i, i < n → f i = g i) :
    PriceCore.sumN n f = PriceCore.sumN n g := by
  rw [PriceMatrix.sumN_range,PriceMatrix.sumN_range]
  exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

theorem sum_change (f g : ℕ → ℕ → ℕ) (h : ∀ i j : Vertex, f i.val j.val = g i.val j.val) :
    PriceCore.sumN 18 (fun j => PriceCore.sumN j fun i => f i j) =
    PriceCore.sumN 18 (fun j => PriceCore.sumN j fun i => g i j) :=
  row_sum 18 (fun j => PriceCore.sumN j fun i => f i j)
    (fun j => PriceCore.sumN j fun i => g i j) fun j hj =>
      row_sum j (fun i => f i j) (fun i => g i j) fun i hi =>
        h ⟨i,hi.trans hj⟩ ⟨j,hj⟩

theorem total_from_slots (w M a s : ℕ)
    (h : ∀ i j : Vertex, Nat.sub (slot 19 M (18*i.val+j.val)) 868 =
      PriceCore.index a s i.val j.val) :
    total w M = PriceCore.points w a s :=
  sum_change (fun i j => slot 72 w (Nat.sub (slot 19 M (Nat.add (Nat.mul 18 i) j)) 868))
    (fun i j => slot 72 w (PriceCore.index a s i j))
    (fun i j => congrArg (slot 72 w) (h i j))

def TableOK : Prop :=
  ∀ g, degrees g = true → ∀ i j : Vertex,
    Nat.sub (slot 19 (PriceMatrix.pricing g) (18*i.val+j.val)) 868 =
      PriceCore.index (PriceMatrix.graph g) (PriceCore.thin (PriceMatrix.graph g)) i.val j.val

theorem total_eq (ht : TableOK) {g : ℕ} (h : degrees g = true) (w : ℕ) :
    total w (PriceMatrix.pricing g) =
      PriceCore.points w (PriceMatrix.graph g) (PriceCore.thin (PriceMatrix.graph g)) :=
  total_from_slots _ _ _ _ (ht g h)

theorem pay_eq (u : ℤ) (w M a : ℕ) (s : ℕ → ℕ) (h : total w M = PriceCore.points w a (s a)) :
    (frcN M fun m => frcN w fun v => decide (0 ≤ u + ((total v m : Int) - 153*2^71))) =
      (frcN a fun x => frcN (s x) fun b => decide (0 ≤ u + ((PriceCore.points w x b : Int) - 153*2^71))) := by
  rw [force,force,force,force,h]

theorem valid (ht : TableOK) {t g : ℕ} (h : test t g = true) : PriceCore.test t g = true :=
  let c := PriceCore.tableAt (PriceCore.col t).val
  let r := Bool.and_eq_true_iff.mp h
  (pay_eq c.1 c.2 (PriceMatrix.pricing g) (PriceMatrix.graph g) PriceCore.thin
    (total_eq ht r.1 c.2)).symm.trans r.2

theorem match_tag (htab : TableOK) (b : Block) (i : ℕ) (h : good b i = true) :
    PriceCore.good b i = true := by
  by_cases ht : (Nat.ble 1 (tag b i) && Nat.ble (tag b i) 9) = true
  · simp only [good, ht, if_true] at h
    simp only [PriceCore.good, ht, if_true]
    exact valid htab h
  · simp only [PriceCore.good, ht, Bool.false_eq_true, if_false]

theorem convert_group (htab : TableOK) {xs : List Block} (h : Group xs) : PriceCore.Group xs :=
  fun b hb i lo hi => match_tag htab b i (h b hb i lo hi)

#print axioms convert_group
end Thomson18.PriceBatch.Proof
