import T18.FactorTinyCorrect
import T18.FactorEnergy

/-! Recover the score from checked slot arithmetic. -/
noncomputable section
namespace Thomson18.Tiny
open Queue Prices Zonal Finset CAP
open FactorReplay (force)
set_option Elab.async false

def family (C : ℕ) (i j : Label) : ℕ := slot 19 C (18*i.val+j.val) - 868

def joint (n m : ℕ) := gram n 18 * 19 + gram m 9

theorem plain_price (B : Bank) (C G : ℕ) (i j : Label) :
    price B C G i j = read B (703 * family C i j + slot 10 G (i.val + 19*j.val)) :=
  force (703 * family C i j + slot 10 G (i.val + 19*j.val)) (read B)

theorem price_eq (B : Bank) (C n m : ℕ) (i j : Label) :
    price B C (joint n m) i j =
      read B (token (family C i j) (field n 18 i j) (field m 9 i j)) :=
  (plain_price B C (joint n m) i j).trans
    (congrArg (fun q => read B (703*family C i j+q)) (mux n m i j))

def amounts (B : Bank) (C n m : ℕ) (i j : Label) :=
  cost (price B C (joint n m) i j)

theorem bound {B : Bank} (hb : 0 < B.size) (hc : Certified B) (C n m : ℕ) (i j : Label)
    (hp : price B C (joint n m) i j < bad) :
    Correction.Bound (columns 0) (index (family C i j)) (dot n 18 i j) (dot m 9 i j)
      (amounts B C n m i j) :=
  have hx := read_correct hb hc (field_le n 18 _ _ i.isLt j.isLt)
    (field_le m 9 _ _ i.isLt j.isLt) ((price_eq B C n m i j).symm.trans_lt hp)
  by
    simpa only [field_cast,Nat.cast_ofNat,add_sub_cancel_right,amounts,price_eq] using hx

theorem triangular (f : ℕ → ℕ → ℕ) :
    FactorFast.addUp 18 (fun j => FactorFast.addUp j (fun i => f i j)) =
      pairs (fun i j => f i j) :=
  PriceScan.Fast.triangular f

theorem value_sum (B : Bank) (C G : ℕ) :
    values B C G = pairs (fun i j => price B C G i j) :=
  triangular (price B C G)

theorem price_le (B : Bank) (C G : ℕ) (i j : Label) (h : i < j) :
    price B C G i j ≤ values B C G :=
  let p := fun a b : Label => price B C G a b
  (FactorReplay.entry_le p i j h).trans_eq ((FactorReplay.sum_spec p).trans (value_sum B C G).symm)

theorem generic_sum (p : Label → Label → ℕ) :
    pairs (fun i j => cost (p i j)) = ((pairs p:ℕ):ℤ) - 153*2^55 := by
  rw [← FactorReplay.pairs_count]
  simp only [pairs, cost, Nat.cast_sum, sum_mul, ← sum_sub_distrib, apply_ite Nat.cast,
    Nat.cast_zero, ite_mul, one_mul, zero_mul, ite_sub_ite, sub_zero]

theorem amount_sum (B : Bank) (C n m : ℕ) :
    pairs (amounts B C n m) = (values B C (joint n m):ℤ) - 153*2^55 :=
  (generic_sum (fun i j => price B C (joint n m) i j)).trans
    (congrArg (fun v : ℕ => (v:ℤ)-153*2^55) (value_sum B C (joint n m)).symm)

theorem evaluate (z t u : ℕ) (p q x y : ℤ) (h : accepted (t+u) z = true)
    (hp : p = (z:ℤ) - 153*2^55) (hq : q = -100084007220140)
    (hx : (t:ℤ) = x + 18*18) (hy : (u:ℤ) = y + 18*9) :
    z < bad ∧ 0 ≤ q + p - 2^38*(x+y) := by
  simp only [accepted, Bool.and_eq_true_iff, Nat.ble_eq, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at h
  omega

theorem base0 : (columns 0).base = -100084007220140 := rfl

theorem apply_result (B : Bank) (C n m : ℕ)
    (h : accepted (trace (gram n 18) + trace (gram m 9)) (values B C (joint n m)) = true) :
    (∀ i j : Label, i < j → price B C (joint n m) i j < bad) ∧
      0 ≤ score (columns 0) n m (amounts B C n m) :=
  let ht := evaluate _ _ _ _ _ _ _ h (amount_sum B C n m) base0
    (trace_cast n 18 le_rfl) (trace_cast m 9 (by decide))
  ⟨fun i j hij => (price_le B C _ i j hij).trans_lt ht.1, ht.2⟩

theorem force_comb (h : ℕ → ℕ → ℕ) (A R S : ℕ) :
    (frcN A fun a => frcN R fun r => frcN S fun s =>
      frcN (Nat.add (Nat.mul r 19) s) fun w =>
        accepted (Nat.add (trace r) (trace s)) (h a w)) =
    accepted (trace R + trace S) (h A (R*19+S)) := by
  simp only [force,Nat.add_eq,Nat.mul_eq]

theorem run_eq (B : Bank) (g n m : ℕ) :
    run B g n m = accepted (trace (gram n 18)+trace (gram m 9))
      (values B (PriceMatrix.pricing g) (joint n m)) :=
  force_comb (values B) (PriceMatrix.pricing g) (gram n 18) (gram m 9)

end Thomson18.Tiny

